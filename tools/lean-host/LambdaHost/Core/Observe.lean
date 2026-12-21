import LambdaHost.Core.JoinSlice
import LambdaHost.Core.Judge
import LambdaHost.Core.UCv

/-! What a change's verdict rechecks. A signed change compares the model it
closes with the slice it loaded. The facts it adds and drops are its closed
delta, and outside them the two agree. A leg observes a fact of its fact type
that carries each of the leg's constants, so a leg on the filings of one
object type does not observe a filing of another. A test none of whose legs
observes a fact of the delta joins the same rows on both sides, and so it
adds no violation. -/
namespace Core.Observe
open Join

/-- A leg's constants with their positions, counted from k. -/
def consts : List Arg → Nat → List (Nat × String)
  | [], _ => []
  | .val n :: as, k => (k, n) :: consts as (k + 1)
  | .var _ :: as, k => consts as (k + 1)

theorem mem_consts : ∀ (as : List Arg) (k i : Nat) (n : String),
    (i, n) ∈ consts as k ↔ ∃ j, i = k + j ∧ as[j]? = some (.val n)
  | [], k, i, n => by simp [consts]
  | .val m :: as, k, i, n => by
    rw [consts, List.mem_cons, mem_consts as (k + 1) i n]
    constructor
    · rintro (h | ⟨j, rfl, hj⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, by simp, by simp⟩
      · exact ⟨j + 1, by omega, by simpa using hj⟩
    · rintro ⟨j, rfl, hj⟩
      cases j with
      | zero =>
        left
        simp only [List.getElem?_cons_zero, Option.some.injEq, Arg.val.injEq] at hj
        simp [hj]
      | succ j => exact .inr ⟨j, by omega, by simpa using hj⟩
  | .var _ :: as, k, i, n => by
    rw [consts, mem_consts as (k + 1) i n]
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact ⟨j + 1, by omega, by simpa using hj⟩
    · rintro ⟨j, rfl, hj⟩
      cases j with
      | zero => simp at hj
      | succ j => exact ⟨j, by omega, by simpa using hj⟩

theorem matches_iff (l : Leg) (xs : List String) :
    JoinSlice.Matches l xs ↔ ∀ p ∈ consts l.args 0, xs[p.1]? = some p.2 := by
  constructor
  · intro h p hp
    obtain ⟨j, hj, ha⟩ := (mem_consts l.args 0 p.1 p.2).mp hp
    rw [hj, Nat.zero_add]
    exact h j p.2 ha
  · intro h i n hi
    exact h (i, n) ((mem_consts l.args 0 i n).mpr ⟨i, by omega, hi⟩)

/-- A leg observes a fact of its fact type holding each of the leg's constants at its position. -/
def observes (l : Leg) (f : Fact) : Bool :=
  f.1 == l.ft && (consts l.args 0).all fun p => f.2[p.1]? == some p.2

theorem observes_iff (l : Leg) (k : String) (xs : List String) :
    observes l (k, xs) = true ↔ k = l.ft ∧ JoinSlice.Matches l xs := by
  rw [matches_iff]
  simp [observes, List.all_eq_true]

private def op (k : String) (f : Form) := Form.comp (.prim k) f

/-- Over a fact, whether it holds the constant n at the position i. -/
def constF (i : Nat) (n : String) : Form :=
  .cond (op "gt" (.pair (.prim "length") (.const (.n (i + 1)))))
    (op "eq" (.pair (.sel (i + 2)) (.const (.a n)))) (.const F)

theorem constF_correct (i : Nat) (n k : String) (xs : List String) :
    evF (constF i n) (Fact.obj (k, xs)) = some (tv (xs[i]? == some n)) := by
  have hlen : evF (op "gt" (.pair (.prim "length") (.const (.n (i + 1))))) (Fact.obj (k, xs)) =
      some (tv (decide (i < xs.length))) := by
    simp only [op, Fact.obj, evF_comp, evF_pair, evF_prim, prim_length, evF_const, Option.bind_some,
      prim_gt_n, List.length_cons, List.length_map]
    simp
  rw [constF, Compare.evF_cond_tv hlen]
  by_cases h : i < xs.length
  · simp only [h, decide_true, ite_true, op, Fact.obj, evF_comp, evF_pair, evF_const, Option.bind_some]
    rw [evF_sel]
    simp [List.getElem?_map, List.getElem?_eq_getElem h, evF_prim, prim_eq, beq_atoms]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, evF_const]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- Over a fact, whether the leg observes it. -/
def legF (l : Leg) : Form :=
  .cond (op "eq" (.pair (.sel 1) (.const (.a l.ft))))
    ((consts l.args 0).foldr (fun p rest => .cond (constF p.1 p.2) rest (.const F)) (.const T))
    (.const F)

private theorem constsF_correct (k : String) (xs : List String) : ∀ cs : List (Nat × String),
    evF (cs.foldr (fun p rest => .cond (constF p.1 p.2) rest (.const F)) (.const T)) (Fact.obj (k, xs)) =
      some (tv (cs.all fun p => xs[p.1]? == some p.2))
  | [] => rfl
  | p :: ps => by
    rw [List.foldr_cons, Compare.evF_cond_tv (constF_correct p.1 p.2 k xs)]
    cases h : (xs[p.1]? == some p.2)
    · simp [h, evF_const]
      rfl
    · simp [h, constsF_correct k xs ps]

theorem legF_correct (l : Leg) (k : String) (xs : List String) :
    evF (legF l) (Fact.obj (k, xs)) = some (tv (observes l (k, xs))) := by
  have ht : evF (op "eq" (.pair (.sel 1) (.const (.a l.ft)))) (Fact.obj (k, xs)) =
      some (tv (k == l.ft)) := by
    simp only [op, Fact.obj, evF_comp, evF_pair, evF_const]
    rw [evF_sel]
    simp [evF_prim, prim_eq, beq_atoms]
  rw [legF, Compare.evF_cond_tv ht, observes]
  cases h : (k == l.ft)
  · simp [evF_const]
    rfl
  · simp [constsF_correct k xs]

/-- Over a fact, whether some leg observes it. -/
def observedF : List Leg → Form
  | [] => .const F
  | l :: ls => .cond (legF l) (.const T) (observedF ls)

theorem observedF_correct (f : Fact) : ∀ legs : List Leg,
    evF (observedF legs) f.obj = some (tv (legs.any (observes · f)))
  | [] => rfl
  | l :: ls => by
    obtain ⟨k, xs⟩ := f
    rw [observedF, Compare.evF_cond_tv (legF_correct l k xs)]
    cases h : observes l (k, xs)
    · simp [h, observedF_correct (k, xs) ls]
    · simp [h, evF_const]
      rfl

/-- Over a population, whether some leg observes one of its facts. -/
def seenF (legs : List Leg) : Form :=
  op "not" (op "null" (.filter (observedF legs)))

theorem seenF_correct (legs : List Leg) (I : List Fact) :
    evF (seenF legs) (popObj I) = some (tv (I.any fun f => legs.any (observes · f))) := by
  have hf : evF (.filter (observedF legs)) (popObj I) =
      some (.q ((I.filter fun f => legs.any (observes · f)).map Fact.obj)) := by
    rw [popObj, evF_filter]
    · rw [List.filter_map]
      congr 3
      apply List.filter_congr
      intro x _
      simp [observedF_correct, holds_tv]
    · intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [observedF_correct]
      rfl
  rw [seenF, op, op, evF_comp, evF_comp, hf, Option.bind_some, evF_prim, prim_null, Option.bind_some,
    evF_prim, prim_not, List.isEmpty_map, isEmpty_filter, Bool.not_not]

/-- Over ⟨closure, loaded slice, closed delta⟩, what w finds where a leg of q observes the delta. -/
def observedAddF (q : JRule) (w : Form) : Form :=
  .cond (.comp (seenF q.legs) (.sel 3)) (.comp w (.pair (.sel 1) (.sel 2))) (.const (.q []))

/-- A test none of whose legs observes a changed fact derives the same rows on both sides. -/
theorem quiet_same (L : List Fact) (q : JRule) {C P I : List Fact}
    (outside : ∀ f, f ∉ I → (f ∈ C ↔ f ∈ P))
    (quiet : ∀ f ∈ I, q.legs.any (observes · f) = false) :
    Same (Join.derive (withLits L C) q) (Join.derive (withLits L P) q) := by
  apply JoinSlice.test_same
  intro l hl xs hx
  by_cases hI : (l.ft, xs) ∈ I
  · have hq := quiet _ hI
    rw [List.any_eq_false] at hq
    exact absurd ((observes_iff l l.ft xs).mpr ⟨rfl, hx⟩) (hq l hl)
  · exact outside _ hI

theorem except_same {A B : List Fact} (h : Same A B) :
    except (A.map Fact.obj) (B.map Fact.obj) = [] := by
  rw [except, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have hb : (B.map Fact.obj).any (Obj.beq f.obj) = true :=
    List.any_eq_true.mpr ⟨f.obj, List.mem_map_of_mem ((h f).mp hf), by rw [obj_beq_eq]; simp⟩
  simp [hb]

/-- The guard is exact: over a closed delta it hides no new violation. -/
theorem observedAddF_exact (L : List Fact) (q : JRule) (w : Form) (C P I : List Fact)
    (outside : ∀ f, f ∉ I → (f ∈ C ↔ f ∈ P))
    (hw : evF w (.q [popObj C, popObj P]) = some (.q (except ((Join.derive (withLits L C) q).map Fact.obj)
      ((Join.derive (withLits L P) q).map Fact.obj)))) :
    evF (observedAddF q w) (.q [popObj C, popObj P, popObj I]) =
      some (.q (except ((Join.derive (withLits L C) q).map Fact.obj)
        ((Join.derive (withLits L P) q).map Fact.obj))) := by
  have hg : evF (.comp (seenF q.legs) (.sel 3)) (.q [popObj C, popObj P, popObj I]) =
      some (tv (I.any fun f => q.legs.any (observes · f))) := by
    rw [evF_comp, evF_sel]
    exact seenF_correct q.legs I
  rw [observedAddF, Compare.evF_cond_tv hg]
  cases hb : I.any fun f => q.legs.any (observes · f)
  · simp only [Bool.false_eq_true, ite_false, evF_const]
    have quiet : ∀ f ∈ I, q.legs.any (observes · f) = false := by
      intro f hf
      rw [List.any_eq_false] at hb
      simpa using hb f hf
    rw [except_same (quiet_same L q outside quiet)]
  · simp only [ite_true]
    rw [evF_comp, evF_pair]
    simp [evF_sel, hw]

/-- newLFWith over a closed delta: a test is rechecked where one of its legs observes the delta.
A mandatory or a test can instead be checked by its own indexed form. -/
def newCFWith (S : CSchema) (mandatory : (List (String × Nat) × String × Nat) → Form → Form)
    (test : JRule → Form → Form := fun _ check => check) : Form :=
  let t := Touch.of (chTable S)
  listF ((S.ucs.map fun u => guardedAddF (t.at [u.1]) (newViolVF (ucVF u.1 u.2) (ucViolF u.1 u.2))) ++
    (S.mcs.map fun m => mandatory m
      (guardedAddF (t.at (mcReads m)) (newViolF (compileMC m.1 m.2.1 m.2.2)))) ++
      (S.tests.map fun q => test q (observedAddF q (newViolF (overLits S q (JoinForm.compileJR q))))) ++
        (S.xucs.map fun x => guardedAddF (t.at (joinReads x)) (newViolVF (xucVF x) (xucViolF x))) ++
          S.subs.map fun s => guardedAddF (t.at (subReads s)) (newViolF (subViolF s)))

structure Correct : Prop where
  leg : ∀ l k xs, observes l (k, xs) = true ↔ k = l.ft ∧ JoinSlice.Matches l xs
  seen : ∀ legs I, evF (seenF legs) (popObj I) = some (tv (I.any fun f => legs.any (observes · f)))
  exact : ∀ L q w C P I, (∀ f, f ∉ I → (f ∈ C ↔ f ∈ P)) →
    evF w (.q [popObj C, popObj P]) = some (.q (except ((Join.derive (withLits L C) q).map Fact.obj)
      ((Join.derive (withLits L P) q).map Fact.obj))) →
    evF (observedAddF q w) (.q [popObj C, popObj P, popObj I]) =
      some (.q (except ((Join.derive (withLits L C) q).map Fact.obj)
        ((Join.derive (withLits L P) q).map Fact.obj)))
  tests : ∀ S mandatory test, newCFWith S mandatory test = listF (
    (S.ucs.map fun u => guardedAddF (touchIn (chTable S) [u.1]) (newViolVF (ucVF u.1 u.2) (ucViolF u.1 u.2))) ++
    (S.mcs.map fun m => mandatory m
      (guardedAddF (touchIn (chTable S) (mcReads m)) (newViolF (compileMC m.1 m.2.1 m.2.2)))) ++
      (S.tests.map fun q => test q (observedAddF q (newViolF (overLits S q (JoinForm.compileJR q))))) ++
        (S.xucs.map fun x => guardedAddF (touchIn (chTable S) (joinReads x)) (newViolVF (xucVF x) (xucViolF x))) ++
          S.subs.map fun s => guardedAddF (touchIn (chTable S) (subReads s)) (newViolF (subViolF s)))

theorem correct : Correct where
  leg := observes_iff
  seen := seenF_correct
  exact := observedAddF_exact
  tests := fun _ _ _ => by simp only [newCFWith, Touch.at_of]

end Core.Observe
