import LambdaHost.Core.KeyedRuns
import LambdaHost.Core.BuildCost

/-!
The syntactic dependencies of a Core.Form and the boundary to the pure μ.

A .prim occurrence can contain any string, including a misspelling or a
host registration. A quoted atom with the same name is ordinary data.
Check every executable occurrence, including both arms of a conditional
and the body of a zero iteration. Distinguish admission of a whole program
from success of one run.

The basis here is at the FP interface. The emitted program uses combining
forms and the definitions in coreTable, including the expansion of a filter
through theta:flatten. The result about the μ uses that fixed table and
requires no registered effect. It retains the bridge's Fits condition.
-/
namespace Core.KernelClosure
open Algebra

/-- Names implemented directly by the μ at this interface. -/
def native := ["tl", "eq", "not", "and", "distl", "distr", "apndl", "id",
  "null", "length", "gt", "+", "*", "chars"]

/-- FP names for definitions and compositions supplied by the lambda files. -/
def library := ["concat", "member", "dedup", "theta:keyed", "theta:at_key",
  "theta:has_key"] ++ givenNames

def basis := native ++ library

/-- No successful primitive of the current evaluator escapes this finite
inventory. A new case in Core.prim must also be accounted for here. -/
theorem absent (p : String) (x : Obj) (h : p ∉ basis) : prim p x = none := by
  unfold prim
  split
  all_goals first | exact absurd (by decide) h | skip
  have no : givenNames.contains p = false := by
    have hn : p ∉ givenNames := fun hp => h (List.mem_append_right _
      (List.mem_append_right _ hp))
    simpa using hn
  rw [no]
  rfl

/-- Every primitive occurrence in source order, retaining repeats. -/
def uses : Form → List String
  | .prim p => [p]
  | .sel _ | .const _ => []
  | .comp f g | .pair f g => uses f ++ uses g
  | .alpha f | .filter f | .iter _ f | .insert f => uses f
  | .cond p f g => uses p ++ uses f ++ uses g

/-- Structural decision without building the occurrence list. -/
def accepts (names : List String) : Form → Bool
  | .prim p => names.contains p
  | .sel _ | .const _ => true
  | .comp f g | .pair f g => accepts names f && accepts names g
  | .alpha f | .filter f | .iter _ f | .insert f => accepts names f
  | .cond p f g => accepts names p && accepts names f && accepts names g

def closed (f : Form) := accepts basis f
def missing (f : Form) := (uses f).filter (!basis.contains ·)

theorem accepts_iff (names : List String) (f : Form) :
    accepts names f = true ↔ ∀ p ∈ uses f, p ∈ names := by
  induction f <;> simp only [uses, accepts, List.forall_mem_append, Bool.and_eq_true, *] <;> simp

theorem closed_iff (f : Form) : closed f = true ↔ missing f = [] := by
  simp [closed, accepts_iff, missing, List.filter_eq_nil_iff]

/-- Restrict interpretation to the available names. Selector zero is
undefined on every object. It cannot invoke a cell or a registration. -/
def restrictTo (names : List String) : Form → Form
  | .prim p => if names.contains p then .prim p else .sel 0
  | .sel k => .sel k
  | .const c => .const c
  | .comp f g => .comp (restrictTo names f) (restrictTo names g)
  | .pair f g => .pair (restrictTo names f) (restrictTo names g)
  | .alpha f => .alpha (restrictTo names f)
  | .filter f => .filter (restrictTo names f)
  | .cond p f g => .cond (restrictTo names p) (restrictTo names f) (restrictTo names g)
  | .iter n f => .iter n (restrictTo names f)
  | .insert f => .insert (restrictTo names f)

theorem restricted_uses (names : List String) (f : Form) :
    uses (restrictTo names f) = (uses f).filter names.contains := by
  induction f <;> simp only [restrictTo, uses, List.filter_append, *] <;>
    first | rfl | split <;> simp_all [uses]

/-- Restricting to the basis preserves *every* result of evF, even on a
form mentioning unknown names. For example an untaken arm can still be
unknown. This lemma does not grant such a form admission. -/
theorem restrictive (f : Form) : evF (restrictTo basis f) = evF f := by
  induction f with
  | prim p =>
    funext x
    simp only [restrictTo]
    split
    · rfl
    · rename_i h
      rw [evF_sel0, evF_prim, absent p x (by simpa using h)]
  | sel | const => rfl
  | comp | pair | cond | iter => funext x; simp only [restrictTo, evF, *]
  | alpha | filter | insert => funext x; cases x <;> simp only [restrictTo, evF, *]

/-- An execution path for arbitrary forms using only closed programs.
This says nothing about extending the syntax with a new effect. -/
theorem represent (f : Form) : closed (restrictTo basis f) = true ∧
    evF (restrictTo basis f) = evF f := by
  refine ⟨?_, restrictive f⟩
  rw [closed, accepts_iff, restricted_uses]
  exact fun p hp => List.contains_iff_mem.mp (List.mem_filter.mp hp).2

/-- Admission rejects unknown calls even when that path would not run.
No callback environment is accepted here. -/
def run (f : Form) (x : Obj) := if closed f then evF f x else none

theorem run_eq (f : Form) (h : closed f) (x : Obj) : run f x = evF f x := by
  simp [run, h]

theorem exact_run (f : Form) (x v : Obj) :
    run f x = some v ↔ missing f = [] ∧ evF f x = some v := by
  by_cases h : closed f = true <;> simp [run, ← closed_iff, h]

/-- The host's actual fuelled evaluator succeeds with an empty registration
table, and the very same fuel suffices with any registered effects. This
is an existence result for successful runs, with no uniform time bound. -/
theorem pure (f : Form) (x v : Obj) (fit : Fits f x) (ok : run f x = some v) :
    ∃ n, ∀ m ≥ n, ∀ reg : Reg, den coreTable reg m f.toV x.toV = some v.toV := by
  have h : Den coreTable (fun _ => none) f.toV x.toV = some v.toV :=
    bridge dedupTable_core f (fun _ => dedupSpec dedupTable_defs) x v fit
      ((exact_run f x v).mp ok).2
  obtain ⟨n,hn⟩ := (Den_eq_some coreTable _).mp h
  exact ⟨n,fun _ hm reg => den_le coreTable reg hm (toOption_eq_some.mpr
    (ev_reg coreTable reg n _ _ _ (toOption_eq_some.mp hn)))⟩

/-- Seven FP operations suffice to report every conflicting ordered pair
of rows for a uniqueness constraint, at arbitrary arity. -/
def seedBasis := ["tl", "eq", "concat", "distl", "distr", "not", "and"]

theorem uc_basis (ft : String) (ks : List Nat) : accepts seedBasis (compileUC ft ks) := by
  have h : accepts seedBasis (testF ks) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change (accepts seedBasis (testF ks) && _) = true
      rw [ih]
      rfl
  change (accepts seedBasis (testF ks) && _) = true
  rw [h]
  rfl

theorem uc_closed (ft : String) (ks : List Nat) : closed (compileUC ft ks) := by
  have sub : ∀ p ∈ seedBasis, p ∈ basis := by decide
  exact (accepts_iff _ _).mpr fun p hp => sub p ((accepts_iff _ _).mp (uc_basis ft ks) p hp)

theorem mc_closed (plays : List (String × Nat)) (ft : String) (k : Nat) :
    closed (compileMC plays ft k) := by
  have h : accepts basis (catF (plays.map fun (f, i) => colF f i)) := by
    induction plays with
    | nil => rfl
    | cons fp ps ih =>
      change (true && (true && accepts basis (catF (ps.map fun (f, i) => colF f i)))) = true
      rw [ih]
      rfl
  change (true && (true && (true && (accepts basis (catF (plays.map fun (f, i) => colF f i)) && true)))) = true
  rw [h]
  rfl

/-- Applying the compiled constraint never needs a registered operation.
Fact type names are operands, so even names outside the basis are legal. -/
theorem uc_result (P : List Fact) (ft : String) (ks : List Nat) (h : ∀ k ∈ ks, Arity P ft k) :
    run (compileUC ft ks) (popObj P) = some (.q ((ucSpec P ft ks).map pairObj)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (compileUC ft ks).toV (popObj P).toV =
        some (Obj.q ((ucSpec P ft ks).map pairObj)).toV := by
  have r := (run_eq _ (uc_closed ft ks) _).trans (compileUC_correct P ft ks h)
  have nd : (compileUC ft ks).usesDedup = false := by
    simp [compileUC, Form.usesDedup, testF_noDedup, pairsF, rowsF_noDedup]
  exact ⟨r, pure _ _ _ (fits_pure _ nd _) r⟩

theorem mc_result (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat)
    (hp : ∀ fp ∈ plays, Arity P fp.1 fp.2) (hk : Arity P ft k) :
    run (compileMC plays ft k) (popObj P) = some (.q ((mcSpec P plays ft k).map .a)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (compileMC plays ft k).toV (popObj P).toV =
        some (Obj.q ((mcSpec P plays ft k).map .a)).toV := by
  have r := (run_eq _ (mc_closed plays ft k) _).trans (compileMC_correct P plays ft k hp hk)
  exact ⟨r, pure _ _ _ (fits_pure _ (compileMC_noDedup plays ft k) _) r⟩

/-- No primitive names need be supplied by the caller. A source form
with unknown names is represented by a closed form, retaining every
success and failure in the FP semantics. -/
theorem sufficient (f : Form) : ∃ g, closed g ∧ ∀ x, run g x = evF f x := by
  obtain ⟨hg, he⟩ := represent f
  exact ⟨_, hg, fun x => (run_eq _ hg x).trans (congrFun he x)⟩

/-! ## Joins

Closure is structural even for a branch selected by the size of the
population at run time. Readers supplied to a compiler must themselves
be closed. Only the default rowsF reader is assumed by jr_closed.
-/
section
open JoinForm

private theorem list_ok : ∀ fs : List Form,
    (∀ f ∈ fs, accepts basis f) → accepts basis (listF fs)
  | [], _ => rfl
  | f :: fs, h => by
    simp [listF, accepts, h f (by simp), list_ok fs (fun g hg => h g (by simp [hg]))]
    decide

private theorem src_ok (s : Src) : accepts basis (srcF s) := by cases s <;> rfl

private theorem proj_ok (S : List Src) : accepts basis (projF S) :=
  list_ok _ (by simp [src_ok])

private theorem check_ok (j : Nat) (c : Chk) : accepts basis (chkF j c) := by
  cases c with
  | val | fresh => rfl
  | src s => simp [chkF, eqF, accepts, src_ok, fieldF]; decide

private theorem checks_ok : ∀ (j : Nat) (cs : List Chk), accepts basis (chksF j cs)
  | _, [] => rfl
  | j, c :: cs => by simp [chksF, and2, accepts, check_ok, checks_ok (j + 1) cs]; decide

private theorem test_ok (n : Nat) (cs : List Chk) : accepts basis (JoinForm.testF n cs) := by
  simp [JoinForm.testF, eqF, accepts, checks_ok]
  decide

private theorem row_key (cs : List Chk) : accepts basis (rowKeyF cs) :=
  list_ok _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)

private theorem fact_key (cs : List Chk) : accepts basis (factKeyF cs) :=
  list_ok _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)

private theorem keep_ok (said : Bool) (cs : List Chk) : accepts basis (JoinForm.keepF said cs) := by
  have hm : accepts basis (keepMemberF said cs) := by
    cases said <;> simp [keepMemberF, keepTest, accepts, row_key, fact_key] <;> decide
  have hk : accepts basis (keepKeyedF said cs) := by
    cases said <;> simp [keepKeyedF, keepTest, factIndexF, accepts, row_key, fact_key] <;> decide
  unfold JoinForm.keepF
  split
  · exact hm
  · simp [accepts, hm, hk, byKeyF, Compare.andF, Compare.gtF]
    decide

private theorem pairs_ok (cs : List Chk) : accepts basis (legPairsF cs) := by
  have key : accepts basis (keyedF cs (.sel 2)) := by
    unfold keyedF
    split
    · rfl
    · simp [accepts, row_key, fact_key]
      decide
  unfold legPairsF
  split
  · rfl
  · simp [accepts, pairs2F, byKeyF, Compare.andF, Compare.gtF, pairsKeyedF, factIndexF, key, row_key, fact_key]
    repeat' first | apply And.intro | decide

private theorem leg_ok {rd : String → Form} (h : ∀ ft, accepts basis (rd ft))
    (B : List Nat) (l : Join.Leg) : accepts basis (legForm B l rd) := by
  have onLeg : ∀ ft n cs, accepts basis (legOnF ft n cs rd) := by
    intro ft n cs
    simp [legOnF, factOkF, accepts, test_ok, h]
    decide
  unfold legForm
  split
  · simp [accepts, legNegF, keep_ok, onLeg]
  · split
    · simp [accepts, legSemiF, keep_ok, onLeg]
    · simp [accepts, legPosF, proj_ok, pairs_ok, test_ok, onLeg]

private theorem legs_ok {rd : String → Form} (h : ∀ ft, accepts basis (rd ft)) :
    ∀ (B : List Nat) (legs : List Join.Leg), accepts basis (legsF B legs rd)
  | _, [] => rfl
  | B, l :: ls => by simp [legsF, accepts, leg_ok h, legs_ok h (nextB B l) ls]

private theorem out_ok (B : List Nat) (a : Join.Arg) (f : Form)
    (h : outF B a = some f) : accepts basis f := by
  cases a with
  | val c => simp [outF] at h; subst h; rfl
  | var i =>
    simp only [outF] at h
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

private theorem outs_ok (B : List Nat) : ∀ (out : List Join.Arg) (fs : List Form),
    out.mapM (outF B) = some fs → ∀ f ∈ fs, accepts basis f
  | [], fs, h => by simp at h; subst h; simp
  | a :: out, fs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f, hf, gs, hgs, rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨out_ok _ _ _ hf, outs_ok B out gs hgs⟩

private theorem shape_ok : ∀ s : DataTypes.Shape, accepts basis s.form
  | .digits n => by
    unfold DataTypes.Shape.form
    split
    · decide
    · simp only [DataTypes.digitsF, DataTypes.isOne, DataTypes.oneOf, Compare.eqF, accepts]; decide
  | .among _ => by simp only [DataTypes.Shape.form, DataTypes.oneOf, accepts]; decide
  | .signed _ s => by simp only [DataTypes.Shape.form, DataTypes.isOne, DataTypes.oneOf, accepts, shape_ok s]; decide
  | .cut _ a b => by
    simp only [DataTypes.Shape.form, DataTypes.isOne, DataTypes.oneOf, DataTypes.cutF, DataTypes.cutStep, DataTypes.uncutF,
      listF, accepts, shape_ok a, shape_ok b]; decide
  | .maybe _ a b => by
    simp only [DataTypes.Shape.form, DataTypes.isOne, DataTypes.oneOf, DataTypes.cutF, DataTypes.cutStep, DataTypes.uncutF,
      listF, accepts, shape_ok a, shape_ok b]; decide
  | .either a b => by simp only [DataTypes.Shape.form, accepts, shape_ok a, shape_ok b]; decide

private theorem type_ok (t : String) : accepts basis (DataTypes.typeF t) := by
  unfold DataTypes.typeF
  split
  · simp only [accepts, shape_ok]; decide
  · rfl

private theorem cmp_ok (B : List Nat) (c : Join.Comp) : accepts basis (cmpF B c) := by
  have holds (op : Join.Op) : accepts basis (Compare.holdsF op) := by cases op <;> decide
  unfold cmpF
  split
  · rename_i fa fb ha hb
    have no : accepts basis (.prim "not") := by decide
    unfold askF
    split
    · simp only [accepts, type_ok, out_ok B _ _ ha, Bool.and_true]
    · simp only [accepts, type_ok, out_ok B _ _ ha, Bool.and_true]; exact no
    · simp [accepts, holds, out_ok B _ _ ha, out_ok B _ _ hb]
  · rfl

private theorem cmps_ok (B : List Nat) : ∀ cs : List Join.Comp, accepts basis (cmpsF B cs)
  | [] => rfl
  | c :: cs => by simp [cmpsF, Compare.andF, accepts, cmp_ok, cmps_ok B cs]; decide

theorem jr_reader_closed {rd : String → Form} (h : ∀ ft, closed (rd ft)) (r : Join.JRule) :
    closed (compileJR r rd) := by
  have pass (B : List Nat) (cs : List Join.Comp) : accepts basis (passF B cs) := by
    unfold passF
    split
    · rfl
    · exact cmps_ok B cs
  unfold compileJR
  split
  · rename_i fs hfs
    simp [closed, accepts, list_ok fs (outs_ok _ _ _ hfs), legs_ok (rd := rd) h, pass]
    decide
  · rfl

theorem jr_closed (r : Join.JRule) : closed (compileJR r) :=
  jr_reader_closed (fun _ => rfl) r

end


/-! ## Validation and bounded creation -/

private theorem keys_ok : ∀ ks, accepts basis (keyF ks)
  | [] => rfl
  | k :: ks => by simp [keyF, accepts, keys_ok ks]; decide

private theorem verdict_ok (ft : String) (ks : List Nat) : accepts basis (ucVF ft ks) := by
  have hold : accepts basis (holdF ks) := by cases ks <;> rfl
  have rows : accepts basis (rowsF ft) := rfl
  simp [ucVF, holdRowsF, accepts, rows, hold, keys_ok]
  decide

private theorem and_ok : ∀ fs : List Form,
    (∀ f ∈ fs, accepts basis f) → accepts basis (andAllF fs)
  | [], _ => rfl
  | f :: fs, h => by
    simp [andAllF, and2, accepts, h f (by simp), and_ok fs (fun g hg => h g (by simp [hg]))]
    decide

private theorem cat_ok : ∀ fs : List Form,
    (∀ f ∈ fs, accepts basis f) → accepts basis (catF fs)
  | [], _ => rfl
  | f :: fs, h => by
    simp [catF, accepts, h f (by simp), cat_ok fs (fun g hg => h g (by simp [hg]))]
    decide

theorem step_closed (rs : List Join.JRule) : closed (stepF rs) := by
  have cat : accepts basis (catF (rs.map JoinForm.compileJR)) := by
    apply cat_ok
    intro f hf
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
    exact jr_closed r
  simp [closed, stepF, accepts, cat]
  decide

/-- All five validation families, including external uniqueness and join
subsets. The schema supplies operands, never new primitive names. -/
theorem valid_closed (S : CSchema) : closed (validF S) := by
  have jr : ∀ r, accepts basis (JoinForm.compileJR r) := jr_closed
  have mc : ∀ ps ft k, accepts basis (compileMC ps ft k) := mc_closed
  apply and_ok
  intro f hf
  simp only [List.mem_append] at hf
  rcases hf with (((hu | hm) | ht) | hx) | hs
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
    exact verdict_ok u.1 u.2
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
    simp [accepts, mc]
    decide
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    unfold overLits
    split <;> simp [accepts, dropLitsF, jr] <;> decide
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    simp [xucVF, accepts, verdict_ok, jr]
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    simp [subVF, subViolF, exceptF, accepts, jr]
    decide

/-- The n-round Form program. The stratified WHILE program createWV is
a lower-level lambda value with a separate execution proof. -/
theorem create_closed (S : CSchema) (n : Nat) : closed (createF S n) := by
  have valid : accepts basis (validF S) := valid_closed S
  have step : accepts basis (stepF S.rules) := step_closed S.rules
  simp [closed, createF, accepts, valid, step]
  decide

theorem jr_result (P : List Fact) (r : Join.JRule) :
    run (JoinForm.compileJR r) (popObj P) = some (popObj (Join.derive P r)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (JoinForm.compileJR r).toV (popObj P).toV =
        some (popObj (Join.derive P r)).toV := by
  have h := (run_eq _ (jr_closed r) _).trans (JoinForm.compileJR_correct P r)
  exact ⟨h, pure _ _ _ (fits_pure _ (JoinForm.compileJR_noDedup r) _) h⟩

theorem valid_result (S : CSchema) (P : List Fact) (h : PosOn S.mcPos P) (fit : VerdictsFit S P) :
    run (validF S) (popObj P) = some (tv (validSpec S P)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV := by
  have ok := (run_eq _ (valid_closed S) _).trans (valid_correct S P h)
  exact ⟨ok, pure _ _ _ (valid_fits S P fit) ok⟩


/-! ## The emitted stratified program

The closure loop adds a small amount of syntax outside Form. This grammar
admits only checked FP leaves and compositions, pairing and WHILE over
checked children. There is no arbitrary named cell. This is a syntactic
result. The assumptions needed for successful execution of this particular
loop are those of createW_lambda.
-/
open Mu

inductive PureCode : V → Prop
  | fp (f : Form) : closed f → PureCode f.toV
  | comp {f g} : PureCode f → PureCode g → PureCode (form "COMP" [f,g])
  | comp3 {f g h} : PureCode f → PureCode g → PureCode h → PureCode (form "COMP" [f,g,h])
  | pair {f g} : PureCode f → PureCode g → PureCode (form "CONS" [f,g])
  | loop {p f} : PureCode p → PureCode f → PureCode (form "WHILE" [p,f])

private theorem source_ok : accepts basis sourceF := rfl

private theorem reads_ok (r : Join.JRule) : accepts basis (legFactsF r) := by
  have keyed : accepts basis (listF ((uniqS (legTypes r)).map typeKF)) :=
    list_ok _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)
  simp [legFactsF, accepts, keyed]
  decide

private theorem lacks_ok (r : Join.JRule) : accepts basis (lacksRF r) := by
  have jr : accepts basis (JoinForm.compileJR r) := jr_closed r
  have lacks : accepts basis diffF := rfl
  have head : accepts basis (headFactsF r.head) := rfl
  simp [lacksRF, accepts, reads_ok, jr, lacks, head]

private theorem fresh_ok (rs : List Join.JRule) : closed (withFreshF rs) := by
  have cat : accepts basis (catF (rs.map lacksRF)) := by
    apply cat_ok
    intro f hf
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
    exact lacks_ok r
  simp [closed, withFreshF, freshF, accepts, cat, source_ok]
  decide

private theorem fresh_delta_ok (rs : List Join.JRule) : closed (.pair (.sel 1) (freshQF rs)) := by
  unfold freshQF
  simp only [closed, accepts, source_ok, typesF, Bool.true_and, Bool.and_true]
  apply cat_ok
  intro f hf
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
  have touch : accepts basis (touchF r) := rfl
  simp [accepts, touch, lacks_ok]

private theorem close_ok (rs : List Join.JRule) : PureCode (closeV rs) := by
  have add : accepts basis addF = true := rfl
  have round : closed (roundF rs) := by
    simp only [closed, roundF, accepts, add, Bool.and_true, Bool.true_and]
    exact fresh_delta_ok rs
  exact .comp3 (.fp (.sel 1) rfl) (.loop (.fp pendingF rfl) (.fp _ round)) (.fp _ (fresh_ok rs))

/-- Each operation a function may be built of is one of the basis. -/
theorem fn_ok (f : Form) : accepts basis (Fn.within f) := by
  induction f with
  | prim p =>
    simp only [Fn.within]
    split
    · rename_i h
      have hs : ∀ q ∈ Fn.allowed, basis.contains q = true := by decide
      simpa [accepts] using hs p (List.contains_iff_mem.mp h)
    · rfl
  | sel | const => rfl
  | _ => simp_all [Fn.within, accepts]

theorem agg_closed (a : Agg.ARule) : closed (Agg.aggF a) := by
  have key : accepts basis (Agg.keyF a.nkey) :=
    list_ok _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)
  have place : accepts basis (Agg.placeF a) := by
    apply list_ok
    intro f hf
    rw [List.mem_append, List.mem_cons] at hf
    rcases hf with h | rfl | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  have fold : accepts basis a.fold := by
    show accepts basis a.op.fold = true
    cases a.op with
    | count => rfl
    | sum => rfl
    | avg => rfl
    | max => rfl
    | min => rfl
    | «calc» s =>
      show accepts basis (Fn.formOf s) = true
      unfold Fn.formOf
      split
      · exact fn_ok _
      · rfl
  have ins : accepts basis (Agg.inputsF a) :=
    list_ok _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)
  have distinct : accepts basis Agg.onceF := rfl
  have fit : accepts basis Agg.fitsF := rfl
  have jr : accepts basis (JoinForm.compileJR a.jr) := jr_closed a.jr
  unfold Agg.aggF
  split
  · simp [closed, Agg.calcF, Agg.rowF, listF, Agg.aRowsF, accepts, key, place, fold, ins, distinct, jr]
    repeat' first | apply And.intro | decide
  · simp [closed, Agg.groupsF, Agg.factKF, Agg.factF, Agg.keyedRowsF, Agg.keyRowF, Agg.valsF, Agg.valsKF,
      Agg.aRowsF, accepts, key, place, fold, distinct, fit, jr]
    repeat' first | apply And.intro | decide

private theorem aggregate_step (aggs : List Agg.ARule) : closed (aggStepF aggs) := by
  have each : accepts basis (listF (.sel 1 :: aggs.map fun a => Form.comp (Agg.aggF a)
      (.comp (legFactsF a.jr) (.sel 2)))) := by
    apply list_ok
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h
    · rfl
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      have ha : accepts basis (Agg.aggF a) = true := agg_closed a
      simp [accepts, ha, reads_ok]
  simp [closed, aggStepF, accepts, each, source_ok]
  all_goals decide

private theorem stratum_ok (p : List Join.JRule × List Agg.ARule) : PureCode (stratAV p) := by
  unfold stratAV
  split
  · exact close_ok p.1
  · exact .comp (close_ok p.1) (.fp _ (aggregate_step p.2))

private theorem strata_ok : ∀ ps, PureCode (closeStrataAV ps)
  | [] => .fp (.prim "id") rfl
  | [p] => stratum_ok p
  | p :: q :: ps => .comp (strata_ok (q :: ps)) (stratum_ok p)

theorem createWV_closed (S : CSchema) : PureCode (createWV S) := by
  have commit : closed (commitF S) := by
    have v : accepts basis (validF S) := valid_closed S
    simp [closed, commitF, accepts, v]
  exact .comp (.fp _ commit) (.pair (.comp (strata_ok (strataA S)) (.fp (inF S.lv) rfl)) (.fp (.sel 1) rfl))


structure Correct : Prop where
  inventory : ∀ names f, accepts names f = true ↔ ∀ p ∈ uses f, p ∈ names
  diagnostic : ∀ f, closed f = true ↔ missing f = []
  restriction : ∀ names f, uses (restrictTo names f) = (uses f).filter names.contains
  sufficient : ∀ f, ∃ g, closed g ∧ ∀ x, run g x = evF f x
  execution : ∀ f x v, run f x = some v ↔ missing f = [] ∧ evF f x = some v
  fuel : ∀ f x v, Fits f x → run f x = some v →
    ∃ n, ∀ m ≥ n, ∀ reg : Reg, den coreTable reg m f.toV x.toV = some v.toV
  uniqueness : ∀ P ft ks, (∀ k ∈ ks, Arity P ft k) →
    run (compileUC ft ks) (popObj P) = some (.q ((ucSpec P ft ks).map pairObj)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (compileUC ft ks).toV (popObj P).toV =
        some (Obj.q ((ucSpec P ft ks).map pairObj)).toV
  mandatory : ∀ P plays ft k, (∀ fp ∈ plays, Arity P fp.1 fp.2) → Arity P ft k →
    run (compileMC plays ft k) (popObj P) = some (.q ((mcSpec P plays ft k).map .a)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (compileMC plays ft k).toV (popObj P).toV =
        some (Obj.q ((mcSpec P plays ft k).map .a)).toV
  joins : ∀ P r, run (JoinForm.compileJR r) (popObj P) = some (popObj (Join.derive P r)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (JoinForm.compileJR r).toV (popObj P).toV =
        some (popObj (Join.derive P r)).toV
  validation : ∀ (S : CSchema) P, PosOn S.mcPos P → VerdictsFit S P →
    run (validF S) (popObj P) = some (tv (validSpec S P)) ∧
    ∃ n, ∀ m ≥ n, ∀ reg : Reg,
      den coreTable reg m (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV
  bounded : ∀ S n, closed (createF S n)
  stratified : ∀ S, PureCode (createWV S)

theorem correct : Correct :=
  ⟨accepts_iff, closed_iff, restricted_uses, sufficient, exact_run, pure, uc_result, mc_result,
    jr_result, valid_result, create_closed, createWV_closed⟩

section
private def unknown := Form.prim "effect:write"
private def dead := Form.cond (.const T) (.prim "id") unknown

#guard native.length == 14 && basis.eraseDups.length == basis.length
#guard closed (.const (.q [.a "effect:write", .a "id"]))
#guard missing dead == ["effect:write"]
#guard missing (.iter 0 unknown) == ["effect:write"]
#guard missing (.pair (.filter unknown) (.insert unknown)) == ["effect:write", "effect:write"]
#guard (evF dead T).isSome && (run dead T).isNone
#guard (run (restrictTo basis dead) T).isSome
#guard closed (compileUC "effect:write" [0,2])
#guard closed (compileMC [("effect:write",0)] "apply" 1)
end

end Core.KernelClosure
