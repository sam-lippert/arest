import LambdaHost.Core.Tables
import LambdaHost.Core.Order
/-
BACKUS'S FORMS OVER THE CORE'S OBJECTS, AND A CONSTRAINT COMPILED INTO THEM. A form is a primitive, a selector, a
constant, a composition, a construction of two, apply-to-all, a filter, a condition, an iteration, or insert (Backus
11.2.3-11.2.4). A primitive is the mu's own or a lambda definition, and one the core leaves to the mu (Core.Tables:
givenNames) means what the mu's run of it answers. Its meaning, evF,
recurses on the form, which is finite, so a form with no named definition is total and needs no fuel; recursion
through named definitions comes in a later layer, with fuel, as the paper's Lemma 1 bounds it. A form is emitted as
an object (Form.obj): the sequence whose head names its controlling operator, which a host applies by metacomposition.

evF is as strict as lambda's mu (Core.Bridge proves the mu answers what evF answers): a selector counts from 1, so
selector 0 is ⊥; a filter applies its test to every member, so a test that is ⊥ on any member makes the filter ⊥,
as lambda's filter, flatten ∘ α(p → [id]; φ̄), is. A theorem over a filter therefore says its test answers on the
members it is given (evF_filter's hypothesis), which is where an arity hypothesis enters (compileUC_correct).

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

/-- A list without repeats, each element kept at its last occurrence, in order: the hosts' theta:dedup. -/
def dedupL : List Obj → List Obj
  | [] => []
  | x :: xs => if xs.any (Obj.beq x) then dedupL xs else x :: dedupL xs

/-! ## Keyed lookup

lambda/base keys rows once and finds a key's rows by halving. theta:keyed pairs each row with its first's text
(rmap:vtext), sorts the pairs by text (rmap:msort), keeps the rows of one text together (rmap:runs) and answers the
function from a text to its rows, as an object: a leaf for each text, and over the leaves conditions, each of which asks
the first text of the later half (theta:tree). theta:at_key applies that function to a key's text, and theta:has_key
asks whether it answers a row. keyedP, atKeyP and hasKeyP are what they answer, on the shapes theta:keyed answers and
within the bound that keeps the places it counts under the mu's largest number. Core.Keyed proves what they find: the
rows whose first is the key, in their order; Core.KeyedRuns proves that lambda's definitions answer them, and in how
many steps. -/

/-- A row with its first's text, as theta:keyed pairs them; ⊥ for a row with no first. -/
def keyEnt : Obj → Option (String × Obj)
  | .q (k :: r) => some (DS.vt k, .q (k :: r))
  | _ => none

/-- The order of keyed pairs by their texts, as le answers on two texts. -/
def leE (a b : String × Obj) : Bool := compare a.1 b.1 != .gt

/-- Whether two pairs have one text. -/
def sameE (a b : String × Obj) : Bool := a.1 == b.1

/-- A run of pairs as its text and its rows. -/
def leafOf : List (String × Obj) → String × List Obj
  | [] => ("", [])
  | e :: es => (e.1, e.2 :: es.map (·.2))

/-- Sorted pairs as each text with its rows. -/
def groupsL (es : List (String × Obj)) : List (String × List Obj) := (DS.runsL sameE es).map leafOf

/-- A text with its rows, as the function that answers them for that text and none for another. -/
def leafO (g : String × List Obj) : Obj := .q [.a "theta:leaf", .a g.1, .q g.2]

/-- The condition theta:tree puts over two halves: the later one, r, where the text it is asked of is no earlier than t,
and else the earlier one, l. -/
def nodeO (t : String) (r l : Obj) : Obj := .q [.a "COND", .q [.a "theta:past", .a t], r, l]

/-- The function from a text to its rows, as an object: the constant <> for no leaf, the leaf for one, and else the
condition on the later half's first text over the functions of the halves. -/
def treeO (gs : List (String × List Obj)) : Obj :=
  match gs with
  | [] => .q [.a "CONST", .q []]
  | [g] => leafO g
  | g :: g' :: r =>
    nodeO ((g :: g' :: r).getD ((r.length + 2) / 2) ("", [])).1 (treeO ((g :: g' :: r).drop ((r.length + 2) / 2)))
      (treeO ((g :: g' :: r).take ((r.length + 2) / 2)))
termination_by gs.length
decreasing_by
  all_goals simp only [List.length_drop, List.length_take, List.length_cons]; omega

/-- theta:keyed on [1, rows]: the rows with their firsts' texts, sorted by text, as the function from a text to its
rows; ⊥ for a row with no first, and for 2^62 rows or more. -/
def keyedP : Obj → Option Obj
  | .q [.n 1, .q rows] =>
    if rows.length < 2 ^ 62 then (rows.mapM keyEnt).map fun es => treeO (groupsL (DS.isort leE es)) else none
  | _ => none

namespace Keyed

/-! ## Texts in order -/

theorem le_iff (s t : String) : (compare s t != .gt) = true ↔ s ≤ t := by
  rw [← Std.LawfulOrderOrd.isLE_compare]; cases compare s t <;> simp [Ordering.isLE]

/-- Sorted by text. -/
abbrev Sorted (s : List (String × Obj)) : Prop := s.Pairwise fun x y => leE x y = true

theorem leE_tot (a b : String × Obj) (h : leE a b = false) : leE b a = true := by
  have h' : ¬ a.1 ≤ b.1 := fun h'' => by rw [leE, (le_iff _ _).mpr h''] at h; cases h
  rw [leE, le_iff]
  rcases Std.le_total (a := a.1) (b := b.1) with h₁ | h₁
  · exact absurd h₁ h'
  · exact h₁

theorem leE_trans (a b c : String × Obj) (h₁ : leE a b = true) (h₂ : leE b c = true) : leE a c = true := by
  rw [leE, le_iff] at h₁ h₂ ⊢
  exact Std.le_trans h₁ h₂

/-! ## A table keyed as the compiler runs it

The insertion sort asks each member of all before it, and a table of an app's pages has ten thousand rows. A stable
merge sort answers the same list (mergeSort_isort), so the compiler keys by that (`@[csimp]` keyedP_eq_keyedPFast). -/

theorem ins_between {β : Type} {le : β → β → Bool} {a : β} {r : List β} (h : ∀ y ∈ r, le a y = true) :
    ∀ l : List β, (∀ b ∈ l, (!le a b) = true) → DS.ins le a (l ++ r) = l ++ a :: r
  | [], _ => match r, h with
    | [], _ => rfl
    | y :: r, h => by simp [DS.ins, h y]
  | b :: l, hl => by
    have hb := hl b List.mem_cons_self
    simp only [Bool.not_eq_true'] at hb
    simp only [List.cons_append, DS.ins, hb, Bool.false_eq_true, ↓reduceIte]
    rw [ins_between h l fun x hx => hl x (List.mem_cons_of_mem _ hx)]

theorem mergeSort_isort {β : Type} {le : β → β → Bool} (tot : ∀ a b, le a b = false → le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ l : List β, l.mergeSort le = DS.isort le l
  | [] => by simp [DS.isort]
  | a :: l => by
    have tot' : ∀ a b, (le a b || le b a) = true := fun a b => by
      cases h : le a b
      · simp [tot a b h]
      · simp
    obtain ⟨l₁, l₂, h, h', hb⟩ := List.mergeSort_cons trans tot' a l
    have sorted := List.pairwise_mergeSort trans tot' (a :: l)
    rw [h] at sorted
    rw [h, DS.isort, ← mergeSort_isort tot trans l, h', ins_between _ l₁ hb]
    exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1

/-- keyedP with its rows sorted by merging. -/
def keyedPFast : Obj → Option Obj
  | .q [.n 1, .q rows] =>
    if rows.length < 2 ^ 62 then (rows.mapM keyEnt).map fun es => treeO (groupsL (es.mergeSort leE)) else none
  | _ => none

@[csimp] theorem keyedP_eq_keyedPFast : @keyedP = @keyedPFast := by
  funext x
  unfold keyedP keyedPFast
  simp only [mergeSort_isort leE_tot leE_trans]

end Keyed

/-- What such a function answers at the text t; ⊥ for an object that is not of its shape. -/
def lookO (t : String) : Obj → Option Obj
  | .q [.a h, .q [.a h', .a k], r, l] =>
    if h = "COND" ∧ h' = "theta:past" then if compare k t != .gt then lookO t r else lookO t l else none
  | .q [.a h, .a k, .q rows] => if h = "theta:leaf" then some (.q (if k = t then rows else [])) else none
  | .q [.a h, .q []] => if h = "CONST" then some (.q []) else none
  | _ => none

/-- theta:at_key: what the function answers at the key's text, the rows whose first is the key. -/
def atKeyP : Obj → Option Obj
  | .q [k, ix] => lookO (DS.vt k) ix
  | _ => none

/-- Whether a sequence has a member, ⊥ for no sequence. -/
def someO : Obj → Option Obj
  | .q rs => some (tv !rs.isEmpty)
  | _ => none

/-- theta:has_key: whether it answers a row. -/
def hasKeyP (x : Obj) : Option Obj := (atKeyP x).bind someO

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
  | "member", .q [x, .q ys] => some (tv (ys.any (Obj.beq x)))
  | "apndl", .q [x, .q ys] => some (.q (x :: ys))
  | "id", x => some x
  | "null", .q [] => some T
  | "null", .q (_ :: _) => some F
  | "dedup", .q xs => some (.q (dedupL xs))
  | "length", .q xs => some (.n xs.length)
  | "gt", .q [.a x, .a y] => some (tv (compare x y == .gt))
  | "gt", .q [.n j, .n k] => some (tv (decide (k < j)))
  | "+", .q [.n j, .n k] => if j + k < 2 ^ 63 then some (.n (j + k)) else none
  | "*", .q [.n j, .n k] => if j * k < 2 ^ 63 then some (.n (j * k)) else none
  | "chars", .a t => some (.q (t.toList.map fun c => .a (String.singleton c)))
  | "theta:keyed", x => keyedP x
  | "theta:at_key", x => atKeyP x
  | "theta:has_key", x => hasKeyP x
  | p, x => if givenNames.contains p then givenPrim p x else none

/-- The forms. -/
inductive Form where
  | prim (p : String)
  | sel (k : Nat)
  | const (c : Obj)
  | comp (f g : Form)
  | pair (f g : Form)
  | alpha (f : Form)
  | filter (p : Form)
  | cond (p f g : Form)
  | iter (n : Nat) (f : Form)
  | insert (f : Form)

/-- Backus's insert under a meaning: /f:<x> = x, /f:<x1, x2..xn> = f:<x1, /f:<x2..xn>>, ⊥ on <> (11.2.4). -/
def insO (g : Obj → Option Obj) : List Obj → Option Obj
  | [] => none
  | [x] => some x
  | x :: y :: l => (insO g (y :: l)).bind fun acc => g (.q [x, acc])

/-- Whether a predicate's answer is T. -/
def holds (r : Option Obj) : Bool := match r with
  | some (.a "T") => true
  | _ => false

/-- The meaning of a form. -/
def evF : Form → Obj → Option Obj
  | .prim p, x => prim p x
  | .sel k, .q xs => if k = 0 then none else xs[k - 1]?
  | .sel _, _ => none
  | .const c, _ => some c
  | .comp f g, x => (evF g x).bind (evF f)
  | .pair f g, x => do let u ← evF f x; let v ← evF g x; pure (.q [u, v])
  | .alpha f, .q xs => (xs.mapM (evF f)).map .q
  | .alpha _, _ => none
  | .filter p, .q xs => (xs.mapM (evF p)).map fun bs => .q (((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1))
  | .filter _, _ => none
  | .cond p f g, x => match evF p x with
    | some (.a "T") => evF f x
    | some (.a "F") => evF g x
    | _ => none
  | .iter n f, x => n.repeat (fun o => o.bind (evF f)) (some x)
  | .insert f, .q xs => insO (evF f) xs
  | .insert _, _ => none

/-- A form as the object a host reads: its controlling operator first. -/
def Form.obj : Form → Obj
  | .prim p => .a p
  | .sel k => .n k
  | .const c => .q [.a "CONST", c]
  | .comp f g => .q [.a "COMP", f.obj, g.obj]
  | .pair f g => .q [.a "CONS", f.obj, g.obj]
  | .alpha f => .q [.a "ALPHA", f.obj]
  | .filter p => .q [.a "FILTER", p.obj]
  | .cond p f g => .q [.a "COND", p.obj, f.obj, g.obj]
  | .iter n f => .q [.a "ITER", .n n, f.obj]
  | .insert f => .q [.a "INSERT", f.obj]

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
theorem evF_filter_def (p : Form) (xs : List Obj) : evF (.filter p) (.q xs) =
    (xs.mapM (evF p)).map fun bs => .q (((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1)) := rfl

/-- Keeping the members a test answers T for, where the test answers on every member, is filtering by it. -/
theorem zip_filter_mapM (p : Obj → Option Obj) :
    ∀ xs : List Obj, (∀ y ∈ xs, (p y).isSome) →
      (xs.mapM p).map (fun bs => ((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1)) =
        some (xs.filter fun y => holds (p y))
  | [], _ => rfl
  | y :: ys, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h y (by simp))
    have ih := zip_filter_mapM p ys (fun z hz => h z (by simp [hz]))
    obtain ⟨bs, hbs⟩ : ∃ bs, ys.mapM p = some bs := by
      cases hm : ys.mapM p with
      | none => rw [hm] at ih; cases ih
      | some bs => exact ⟨bs, rfl⟩
    rw [hbs] at ih
    simp only [Option.map_some, Option.some.injEq] at ih
    have hm : (y :: ys).mapM p = some (b :: bs) := by simp [List.mapM_cons, hb, hbs]
    rw [hm]
    simp only [Option.map_some, List.zip_cons_cons, List.filter_cons, hb]
    split <;> simp [ih]

/-- A filter whose test answers on every member keeps the members it answers T for. A test that answers ⊥ on any
member makes the filter ⊥, as lambda's filter is: flatten ∘ α(p → [id]; φ̄) applies p to every member. -/
theorem evF_filter (p : Form) (xs : List Obj) (h : ∀ y ∈ xs, (evF p y).isSome) :
    evF (.filter p) (.q xs) = some (.q (xs.filter fun y => holds (evF p y))) := by
  have hz := zip_filter_mapM (evF p) xs h
  rw [evF_filter_def]
  cases hm : xs.mapM (evF p) with
  | none => rw [hm] at hz; cases hz
  | some bs =>
    rw [hm, Option.map_some, Option.some.injEq] at hz
    rw [Option.map_some, hz]
theorem evF_sel (k : Nat) [hk : NeZero k] (xs : List Obj) : evF (.sel k) (.q xs) = xs[k - 1]? := by
  simp [evF, hk.ne]
theorem evF_sel0 (x : Obj) : evF (.sel 0) x = none := by cases x <;> rfl
theorem evF_iter0 (f : Form) (x : Obj) : evF (.iter 0 f) x = some x := rfl
theorem evF_iter_succ (n : Nat) (f : Form) (x : Obj) :
    evF (.iter (n + 1) f) x = (evF (.iter n f) x).bind (evF f) := rfl
theorem evF_cond_T (p f g : Form) (x : Obj) (h : evF p x = some T) : evF (.cond p f g) x = evF f x := by
  simp [evF, h, T]
theorem evF_cond_F (p f g : Form) (x : Obj) (h : evF p x = some F) : evF (.cond p f g) x = evF g x := by
  simp [evF, h, F]
theorem evF_const (c x : Obj) : evF (.const c) x = some c := rfl

/-- An iteration is its first step, then the rest. -/
theorem iter_succ' (f : Form) : ∀ (n : Nat) (x : Obj), evF (.iter (n + 1) f) x = (evF f x).bind (evF (.iter n f))
  | 0, x => by
    rw [evF_iter_succ, evF_iter0, Option.bind_some]
    cases evF f x <;> rfl
  | n + 1, x => by
    rw [evF_iter_succ, iter_succ' f n x, Option.bind_assoc]
    rfl

theorem prim_eq (x y : Obj) : prim "eq" (.q [x, y]) = some (tv (Obj.beq x y)) := by simp [prim]
theorem prim_apndl (x : Obj) (ys : List Obj) : prim "apndl" (.q [x, .q ys]) = some (.q (x :: ys)) := by
  simp [prim]
theorem prim_id (x : Obj) : prim "id" x = some x := by cases x <;> simp [prim]
theorem prim_null (xs : List Obj) : prim "null" (.q xs) = some (tv xs.isEmpty) := by
  cases xs <;> simp [prim, tv]
theorem prim_tl (x : Obj) (xs : List Obj) : prim "tl" (.q (x :: xs)) = some (.q xs) := by simp [prim]
theorem prim_gt_a (x y : String) : prim "gt" (.q [.a x, .a y]) = some (tv (compare x y == .gt)) := by simp [prim]
theorem prim_gt_n (j k : Nat) : prim "gt" (.q [.n j, .n k]) = some (tv (decide (k < j))) := by simp [prim]
theorem prim_plus (j k : Nat) (h : j + k < 2 ^ 63) : prim "+" (.q [.n j, .n k]) = some (.n (j + k)) := by
  simp [prim, h]
theorem prim_times (j k : Nat) (h : j * k < 2 ^ 63) : prim "*" (.q [.n j, .n k]) = some (.n (j * k)) := by
  simp [prim, h]
theorem prim_chars (t : String) : prim "chars" (.a t) = some (.q (t.toList.map fun c => .a (String.singleton c))) := by
  simp [prim]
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

/-- The construction [f₁, …, fₙ]: the sequence of what each form answers. -/
def listF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "apndl") (.pair f (listF fs))

theorem evF_listF (x : Obj) : ∀ (fs : List Form), evF (listF fs) x = (fs.mapM fun f => evF f x).map Obj.q
  | [] => rfl
  | f :: fs => by
    rw [listF, evF_comp, evF_pair, evF_listF x fs]
    cases h1 : evF f x with
    | none => simp [List.mapM_cons, h1]
    | some u =>
      cases h2 : fs.mapM (fun f => evF f x) with
      | none => simp [List.mapM_cons, h1, h2]
      | some us => simp [List.mapM_cons, h1, h2, evF_prim, prim_apndl]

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
  have hv : ∀ f : Fact, evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) f.obj = some (tv (f.1 == ft)) := by
    intro f
    rw [evF_comp, evF_pair]
    simp only [Fact.obj, evF_sel, evF_const, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_prim, prim_eq]
    rfl
  have hp : ∀ f : Fact, holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) f.obj) = (f.1 == ft) := by
    intro f; rw [hv, holds_tv]
  rw [rowsF, evF_comp, popObj, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hv]; rfl), Option.bind_some, evF_alpha]
  rw [List.filter_map]
  have hc : ((fun y => holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) y)) ∘ Fact.obj) =
      fun f : Fact => f.1 == ft := by funext f; exact hp f
  rw [hc, mapM_some (evF (.prim "tl")) (fun o => match o with | .q (_ :: xs) => .q xs | o => o)]
  · simp only [ofType, Option.map_some, List.map_map]
    congr 2
  · intro x hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    simp [Fact.obj, evF_prim, prim_tl]

/-- An object a reader reads as the population P: each fact type's facts, each the sequence of its values, in P's
order, as the reader's form for the fact type answers them. A population of fact objects is read so by rowsF
(rows_reads), and a population given fact type by fact type by a form that finds its fact type's part, so a form that
reads its population only through a reader reads either. -/
def Reads (rd : String → Form) (X : Obj) (P : List Fact) : Prop :=
  ∀ ft, evF (rd ft) X = some (.q ((ofType P ft).map row))

theorem rows_reads (P : List Fact) : Reads rowsF (popObj P) P := rows_correct P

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

set_option linter.unusedSimpArgs false in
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

/-- A population has every fact of a fact type at least as long as a position, for the roles a constraint reads. -/
def Arity (P : List Fact) (ft : String) (k : Nat) : Prop := ∀ r ∈ ofType P ft, k < r.length

/-- The compiled uniqueness constraint answers exactly its violations, over any population. -/
theorem compileUC_correct (P : List Fact) (ft : String) (ks : List Nat) (ha : ∀ k ∈ ks, Arity P ft k) :
    evF (compileUC ft ks) (popObj P) = some (.q ((ucSpec P ft ks).map pairObj)) := by
  rw [compileUC, evF_comp, pairs_correct _ _ _ (rows_correct P ft), Option.bind_some, evF_filter _ _ (by
    intro o ho
    obtain ⟨a, haa, hoa⟩ := List.mem_flatMap.mp ho
    obtain ⟨b, hbb, rfl⟩ := List.mem_map.mp hoa
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp haa
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hbb
    have hall : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      simp [List.getElem?_eq_getElem (ha k hk x hx), List.getElem?_eq_getElem (ha k hk y hy)]
    have := test_val x y ks
    simp only [hall, ↓reduceIte] at this
    show (evF (testF ks) (pairObj (x, y))).isSome = true
    rw [this]; rfl)]
  congr 2
  have hp : (((ofType P ft).map row).flatMap fun a => ((ofType P ft).map row).map fun b => Obj.q [a, b]) =
      ((ofType P ft).flatMap fun x => (ofType P ft).map fun y => (x, y)).map pairObj := by
    simp [List.flatMap_map, List.map_flatMap, List.map_map, pairObj, Function.comp_def]
  rw [hp, List.filter_map, ucSpec]
  congr 1
  apply List.filter_congr
  intro ⟨x, y⟩ _
  simp only [Function.comp, test_holds]

/-! ## A mandatory constraint, compiled -/

/-- The values at a position of each fact of a fact type, its facts read by rd. -/
def colF (ft : String) (k : Nat) (rd : String → Form := rowsF) : Form := .comp (.alpha (.sel (k + 1))) (rd ft)

/-- The concatenation of the lists some forms answer. -/
def catF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "concat") (.pair f (catF fs))

/-- The compiled mandatory constraint: each object that plays one of the roles `plays` (fact type, position) and
does not play the mandatory role, position `k` of `ft`, the population read by rd. -/
def compileMC (plays : List (String × Nat)) (ft : String) (k : Nat) (rd : String → Form := rowsF) : Form :=
  .comp (.alpha (.sel 1))
    (.comp (.filter (.comp (.prim "not") (.prim "member")))
      (.comp (.prim "distr") (.pair (catF (plays.map fun (f, p) => colF f p rd)) (colF ft k rd))))

/-- What it should answer: the players of the roles `plays`, in order, that do not play the mandatory role. -/
def mcSpec (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) : List String :=
  let mand := (ofType P ft).filterMap (·[k]?)
  (plays.flatMap fun (f, p) => (ofType P f).filterMap (·[p]?)).filter fun x => !mand.contains x

/-- Under the arity, the column read row by row is the values at the position. -/
theorem col_rows (k : Nat) : ∀ rs : List (List String), (∀ r ∈ rs, k < r.length) →
    (rs.map row).map (fun o => match o with | .q xs => (xs[k]?).getD o | o => o) = (rs.filterMap (·[k]?)).map .a
  | [], _ => rfl
  | r :: rs, h => by
    have hk := h r (by simp)
    simp only [List.map_cons, List.filterMap_cons, List.getElem?_eq_getElem hk, row, List.getElem?_map,
      Option.map_some, Option.getD_some, col_rows k rs (fun r' hr => h r' (by simp [hr]))]

theorem col_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (ft : String) (k : Nat)
    (h : Arity P ft k) : evF (colF ft k rd) X = some (.q (((ofType P ft).filterMap (·[k]?)).map .a)) := by
  rw [colF, evF_comp, hX ft, Option.bind_some, evF_alpha]
  rw [mapM_some (evF (.sel (k + 1))) (fun o => match o with | .q xs => (xs[k]?).getD o | o => o)]
  · rw [col_rows k _ h]; rfl
  · intro o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    have hk := h r hr
    simp [row, evF_sel, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem prim_concat2 (xs ys : List Obj) : prim "concat" (.q [.q xs, .q ys]) = some (.q (xs ++ ys)) := by
  have := prim_concat [xs, ys]
  simpa using this

/-- Concatenating what the forms answer is concatenating their answers. -/
theorem cat_correct (x : Obj) : ∀ fs : List (Form × List String), (∀ fv ∈ fs, evF fv.1 x = some (.q (fv.2.map .a))) →
    evF (catF (fs.map Prod.fst)) x = some (.q ((fs.flatMap Prod.snd).map .a))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, catF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      cat_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [List.flatMap_cons, List.map_append]

theorem member_atoms (c : String) (s : List String) :
    prim "member" (.q [.a c, .q (s.map .a)]) = some (tv (s.contains c)) := by
  simp only [prim]
  congr 2
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp only [List.map_cons, List.any_cons, beq_atoms, ih, List.contains_cons]

/-- The compiled mandatory constraint answers exactly its violations, over any population with its fact types'
arity, however a reader reads it. -/
theorem compileMC_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (plays : List (String × Nat)) (ft : String) (k : Nat)
    (hp : ∀ fp ∈ plays, Arity P fp.1 fp.2) (hk : Arity P ft k) :
    evF (compileMC plays ft k rd) X = some (.q ((mcSpec P plays ft k).map .a)) := by
  have hc := cat_correct X (plays.map fun (f, p) => (colF f p rd, (ofType P f).filterMap (·[p]?)))
    (by
      intro fv hfv
      obtain ⟨⟨f, p⟩, hfp, rfl⟩ := List.mem_map.mp hfv
      exact col_correctR hX f p (hp (f, p) hfp))
  rw [List.map_map] at hc
  have hfst : (Prod.fst ∘ fun x : String × Nat => (colF x.1 x.2 rd, (ofType P x.1).filterMap (·[x.2]?))) =
      fun x : String × Nat => colF x.1 x.2 rd := rfl
  rw [hfst, List.flatMap_map] at hc
  rw [compileMC, evF_comp, evF_comp, evF_comp, evF_pair]
  have hpl : (plays.map fun (f, p) => colF f p rd) = plays.map fun x => colF x.1 x.2 rd := rfl
  rw [hpl, hc, Option.bind_some, col_correctR hX ft k hk, Option.bind_some, Option.bind_some, evF_prim, prim_distr,
    Option.bind_some, evF_filter _ _ (by
      intro y hy
      obtain ⟨_, hc, rfl⟩ := List.mem_map.mp hy
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
      simp only [evF_comp, evF_prim, member_atoms, Option.bind_some, prim_not]
      rfl), Option.bind_some, evF_alpha]
  rw [List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun y => Obj.q [y, .q (((ofType P ft).filterMap (·[k]?)).map .a)]) id]
  · simp only [List.map_id, mcSpec, Option.map_some]
    congr 2
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp, evF_comp, evF_prim, member_atoms, Option.bind_some, prim_not, holds_tv]
  · intro o _
    rfl

theorem compileMC_correct (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat)
    (hp : ∀ fp ∈ plays, Arity P fp.1 fp.2) (hk : Arity P ft k) :
    evF (compileMC plays ft k) (popObj P) = some (.q ((mcSpec P plays ft k).map .a)) :=
  compileMC_correctR (rows_reads P) plays ft k hp hk

end Core
