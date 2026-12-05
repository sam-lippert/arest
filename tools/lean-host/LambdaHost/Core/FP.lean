import LambdaHost.Core.Seed
/-
BACKUS'S FORMS OVER THE CORE'S OBJECTS, AND A CONSTRAINT COMPILED INTO THEM. A form is a primitive, a selector, a
constant, a composition, a construction of two, apply-to-all, or a filter (Backus 11.2.3-11.2.4). Its meaning, evF,
recurses on the form, which is finite, so a form with no named definition is total and needs no fuel; recursion
through named definitions comes in a later layer, with fuel, as the paper's Lemma 1 bounds it. A form is emitted as
an object (Form.obj): the sequence whose head names its controlling operator, which a host applies by metacomposition.

A uniqueness constraint compiles to a form (compileUC): the facts of its fact type paired with each other, kept where
they differ and agree on every spanned position. That form is the constraint's lambda; compileUC_correct says it means
exactly the constraint.
-/
namespace Core

def T : Obj := .a "T"
def F : Obj := .a "F"
def tv (b : Bool) : Obj := if b then T else F

/-- Equality of objects, structurally. -/
def Obj.beq : Obj → Obj → Bool
  | .a s, .a t => s == t
  | .n j, .n k => j == k
  | .q xs, .q ys => beqList xs ys
  | _, _ => false
where
  beqList : List Obj → List Obj → Bool
    | [], [] => true
    | x :: xs, y :: ys => Obj.beq x y && beqList xs ys
    | _, _ => false

theorem beqList_atoms : ∀ (xs ys : List String), Obj.beq.beqList (xs.map Obj.a) (ys.map Obj.a) = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, Obj.beq.beqList, Obj.beq, beqList_atoms xs ys, List.cons_beq_cons]

/-- A sequence's elements. -/
def Obj.seq? : Obj → Option (List Obj)
  | .q ys => some ys
  | _ => none

/-- The primitives. -/
def prim : String → Obj → Option Obj
  | "tl", .q (_ :: xs) => some (.q xs)
  | "eq", .q [x, y] => some (tv (Obj.beq x y))
  | "not", .a "T" => some F
  | "not", .a "F" => some T
  | "and", .q [.a "T", .a "T"] => some T
  | "and", .q [.a "T", .a "F"] => some F
  | "and", .q [.a "F", .a "T"] => some F
  | "and", .q [.a "F", .a "F"] => some F
  | "distl", .q [y, .q zs] => some (.q (zs.map fun z => .q [y, z]))
  | "distr", .q [.q ys, z] => some (.q (ys.map fun y => .q [y, z]))
  | "concat", .q xs => (xs.mapM Obj.seq?).map (.q ∘ List.flatten)
  | _, _ => none

/-- The forms. -/
inductive Form where
  | prim (p : String)
  | sel (k : Nat)
  | const (c : Obj)
  | comp (f g : Form)
  | pair (f g : Form)
  | alpha (f : Form)
  | filter (p : Form)

/-- Whether a predicate's answer is T. -/
def holds (r : Option Obj) : Bool := match r with
  | some (.a "T") => true
  | _ => false

/-- The meaning of a form. -/
def evF : Form → Obj → Option Obj
  | .prim p, x => prim p x
  | .sel k, .q xs => xs[k - 1]?
  | .sel _, _ => none
  | .const c, _ => some c
  | .comp f g, x => (evF g x).bind (evF f)
  | .pair f g, x => do let u ← evF f x; let v ← evF g x; pure (.q [u, v])
  | .alpha f, .q xs => (xs.mapM (evF f)).map .q
  | .alpha _, _ => none
  | .filter p, .q xs => some (.q (xs.filter fun y => holds (evF p y)))
  | .filter _, _ => none

/-- A form as the object a host reads: its controlling operator first. -/
def Form.obj : Form → Obj
  | .prim p => .a p
  | .sel k => .n k
  | .const c => .q [.a "CONST", c]
  | .comp f g => .q [.a "COMP", f.obj, g.obj]
  | .pair f g => .q [.a "CONS", f.obj, g.obj]
  | .alpha f => .q [.a "ALPHA", f.obj]
  | .filter p => .q [.a "FILTER", p.obj]

/-! ## A uniqueness constraint, compiled -/

/-- The facts of a fact type, each as the sequence of its values. -/
def rowsF (ft : String) : Form :=
  .comp (.alpha (.prim "tl")) (.filter (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))))

/-- Every ordered pair of a list with itself. -/
def pairsF (rows : Form) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.comp (.prim "distr") (.pair rows rows)))

/-- Two forms both true. -/
def and2 (a b : Form) : Form := .comp (.prim "and") (.pair a b)

/-- The two sides of a pair agree at position k (counted from 0). -/
def agreeAt (k : Nat) : Form := .comp (.prim "eq") (.pair (.comp (.sel (k + 1)) (.sel 1)) (.comp (.sel (k + 1)) (.sel 2)))

/-- The two sides differ, and agree at every spanned position. -/
def testF : List Nat → Form
  | [] => .comp (.prim "not") (.prim "eq")
  | k :: ks => and2 (testF ks) (agreeAt k)

/-- The compiled uniqueness constraint over a fact type and the positions it spans. -/
def compileUC (ft : String) (ks : List Nat) : Form := .comp (.filter (testF ks)) (pairsF (rowsF ft))

/-- What it should answer: the ordered pairs of distinct facts of the type agreeing on every spanned position (each
position present in both). -/
def ucSpec (P : List Fact) (ft : String) (ks : List Nat) : List (List String × List String) :=
  let rows := ofType P ft
  (rows.flatMap fun x => rows.map fun y => (x, y)).filter fun (x, y) =>
    x != y && ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?

def row (vs : List String) : Obj := .q (vs.map .a)
def pairObj (p : List String × List String) : Obj := .q [row p.1, row p.2]

/-! ## Each form, by its definition -/

theorem evF_prim (p : String) (x : Obj) : evF (.prim p) x = prim p x := rfl
theorem evF_comp (f g : Form) (x : Obj) : evF (.comp f g) x = (evF g x).bind (evF f) := rfl
theorem evF_pair (f g : Form) (x : Obj) :
    evF (.pair f g) x = (evF f x).bind fun u => (evF g x).bind fun v => some (.q [u, v]) := rfl
theorem evF_alpha (f : Form) (xs : List Obj) : evF (.alpha f) (.q xs) = (xs.mapM (evF f)).map .q := rfl
theorem evF_filter (p : Form) (xs : List Obj) :
    evF (.filter p) (.q xs) = some (.q (xs.filter fun y => holds (evF p y))) := rfl
theorem evF_sel (k : Nat) (xs : List Obj) : evF (.sel k) (.q xs) = xs[k - 1]? := rfl
theorem evF_const (c x : Obj) : evF (.const c) x = some c := rfl

theorem prim_eq (x y : Obj) : prim "eq" (.q [x, y]) = some (tv (Obj.beq x y)) := by simp [prim]
theorem prim_tl (x : Obj) (xs : List Obj) : prim "tl" (.q (x :: xs)) = some (.q xs) := by simp [prim]
theorem prim_distl (y : Obj) (zs : List Obj) : prim "distl" (.q [y, .q zs]) = some (.q (zs.map fun z => .q [y, z])) := by
  simp [prim]
theorem prim_distr (ys : List Obj) (z : Obj) : prim "distr" (.q [.q ys, z]) = some (.q (ys.map fun y => .q [y, z])) := by
  simp [prim]
theorem prim_concat (xs : List (List Obj)) : prim "concat" (.q (xs.map .q)) = some (.q xs.flatten) := by
  have : (xs.map Obj.q).mapM Obj.seq? = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, Obj.seq?, ih]
  simp [prim, this]

/-- mapM over a list where every element succeeds. -/
theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some f g xs (fun y hy => h y (by simp [hy]))]
    rfl

/-! ## Why it is right -/

theorem holds_tv (b : Bool) : holds (some (tv b)) = b := by cases b <;> rfl

theorem rows_correct (P : List Fact) (ft : String) :
    evF (rowsF ft) (popObj P) = some (.q ((ofType P ft).map row)) := by
  have hp : ∀ f : Fact, holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) f.obj) = (f.1 == ft) := by
    intro f
    rw [evF_comp, evF_pair]
    simp only [Fact.obj, evF_sel, evF_const, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_prim, prim_eq, holds_tv]
    rfl
  rw [rowsF, evF_comp, popObj, evF_filter, Option.bind_some, evF_alpha]
  rw [List.filter_map]
  have hc : ((fun y => holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) y)) ∘ Fact.obj) =
      fun f : Fact => f.1 == ft := by funext f; exact hp f
  rw [hc, mapM_some (evF (.prim "tl")) (fun o => match o with | .q (_ :: xs) => .q xs | o => o)]
  · simp only [ofType, Option.map_some, List.map_map]
    congr 2
  · intro x hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    simp [Fact.obj, evF_prim, prim_tl]

theorem pairs_correct (rows : Form) (x : Obj) (rs : List Obj) (h : evF rows x = some (.q rs)) :
    evF (pairsF rows) x = some (.q (rs.flatMap fun a => rs.map fun b => .q [a, b])) := by
  rw [pairsF, evF_comp, evF_comp, evF_comp, evF_pair, h]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, evF_alpha,
    mapM_some (evF (.prim "distl")) (fun o => match o with | .q [a, _] => .q (rs.map fun b => .q [a, b]) | o => o)]
  · rw [Option.map_some, Option.bind_some, List.map_map]
    have : ((fun o => match o with | .q [a, _] => Obj.q (rs.map fun b => .q [a, b]) | o => o) ∘
        fun y => Obj.q [y, .q rs]) = Obj.q ∘ fun a => rs.map fun b => .q [a, b] := by
      funext a; rfl
    rw [this, ← List.map_map, evF_prim, prim_concat, List.flatMap]
  · intro o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    exact (evF_prim _ _).trans (prim_distl a rs)

theorem prim_not (b : Bool) : prim "not" (tv b) = some (tv !b) := by cases b <;> simp [prim, tv, T, F]
theorem prim_and (b c : Bool) : prim "and" (.q [tv b, tv c]) = some (tv (b && c)) := by
  cases b <;> cases c <;> simp [prim, tv, T, F]

theorem beq_atoms (s t : String) : Obj.beq (.a s) (.a t) = (s == t) := rfl
theorem beq_rows (x y : List String) : Obj.beq (row x) (row y) = (x == y) := by
  simp only [row, Obj.beq]; exact beqList_atoms x y

theorem row_get (x : List String) (k : Nat) : (x.map Obj.a)[k]? = x[k]?.map Obj.a := by
  simp [List.getElem?_map]

/-- Agreement at a position: defined where both rows have it, and then whether they agree. -/
theorem agree_val (x y : List String) (k : Nat) :
    evF (agreeAt k) (pairObj (x, y)) =
      if (x[k]?).isSome && (y[k]?).isSome then some (tv (x[k]? == y[k]?)) else none := by
  simp only [agreeAt, evF_comp, evF_pair, pairObj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, row, Nat.add_sub_cancel, row_get]
  have h1 : ([Obj.q (x.map Obj.a), Obj.q (y.map Obj.a)])[1]? = some (Obj.q (y.map Obj.a)) := rfl
  rw [h1, Option.bind_some, evF_sel, Nat.add_sub_cancel, row_get]
  cases hx : x[k]? <;> cases hy : y[k]? <;> simp [evF_prim, prim_eq, beq_atoms]

/-- The test: defined where both rows have every spanned position, and then whether they differ and agree there. -/
theorem test_val (x y : List String) : ∀ ks : List Nat,
    evF (testF ks) (pairObj (x, y)) =
      if ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) then some (tv (x != y && ks.all fun k => x[k]? == y[k]?))
      else none
  | [] => by
    simp only [testF, evF_comp, evF_prim, pairObj, prim_eq, beq_rows, Option.bind_some, prim_not, List.all_nil,
      ite_true, Bool.and_true]
    rfl
  | k :: ks => by
    rw [testF, and2, evF_comp, evF_pair, test_val x y ks, agree_val]
    simp only [List.all_cons]
    by_cases hk : (x[k]?).isSome && (y[k]?).isSome <;> by_cases hs : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome)
    all_goals simp only [hk, hs, ite_true, ite_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Option.bind_some, Option.bind_none, evF_prim, prim_and]
    · congr 2; cases (x != y) <;> cases (x[k]? == y[k]?) <;> cases (ks.all fun k => x[k]? == y[k]?) <;> rfl
    all_goals rfl

/-- `all` over a list depends only on the predicate at the list's members. -/
theorem all_mem_congr {α : Type} (p q : α → Bool) : ∀ l : List α, (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a (by simp), all_mem_congr p q l (fun b hb => h b (by simp [hb]))]

/-- Whether the test holds: exactly the specification's condition. -/
theorem test_holds (x y : List String) (ks : List Nat) :
    holds (evF (testF ks) (pairObj (x, y))) = (x != y && ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) := by
  rw [test_val]
  by_cases hs : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) = true
  · simp only [hs, ite_true, holds_tv]
    congr 1
    apply all_mem_congr
    intro k hk
    have := List.all_eq_true.mp hs k hk
    simp only [Bool.and_eq_true] at this
    simp [this.1]
  · have hf : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) = false := by simpa using hs
    simp only [hf, Bool.false_eq_true, ite_false, holds]
    obtain ⟨k, hk, hns⟩ := List.all_eq_false.mp hf
    have : ks.all (fun k => (x[k]?).isSome && x[k]? == y[k]?) = false := by
      apply List.all_eq_false.mpr
      refine ⟨k, hk, ?_⟩
      cases hx : x[k]? <;> cases hy : y[k]? <;> simp_all
    rw [this, Bool.and_false]

/-- The compiled uniqueness constraint answers exactly its violations, over any population. -/
theorem compileUC_correct (P : List Fact) (ft : String) (ks : List Nat) :
    evF (compileUC ft ks) (popObj P) = some (.q ((ucSpec P ft ks).map pairObj)) := by
  rw [compileUC, evF_comp, pairs_correct _ _ _ (rows_correct P ft), Option.bind_some, evF_filter]
  congr 2
  have hp : (((ofType P ft).map row).flatMap fun a => ((ofType P ft).map row).map fun b => Obj.q [a, b]) =
      ((ofType P ft).flatMap fun x => (ofType P ft).map fun y => (x, y)).map pairObj := by
    simp [List.flatMap_map, List.map_flatMap, List.map_map, pairObj, Function.comp_def]
  rw [hp, List.filter_map, ucSpec]
  congr 1
  apply List.filter_congr
  intro ⟨x, y⟩ _
  simp only [Function.comp, test_holds]

end Core
