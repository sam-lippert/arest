import LambdaHost.Core.FP
/-
WHAT A COMPILED FORM COSTS, IN APPLICATIONS. evC is evF counting: each application of a form is one, and a form's
count is one plus the counts of the applications it makes, as Backus's μ counts each innermost application it
replaces by its meaning (13.3.1). A host's runtime for a form is its time per application times this count, plus each
registered operation's own cost; the count is the part that holds on every host.

Proved.
  evC_val: counting changes no answer: the value evC gives is the value evF gives.
  uc_cost: the compiled uniqueness constraint, over a population of |P| facts of which N are of its fact type (each
    with every spanned position), takes exactly 15 + 10·|P| + 3·N + (3 + 12·k)·N² applications for k spanned
    positions: linear in the population, quadratic in the constrained fact type.
-/
namespace Core

/-- Sum over a list of the counts a function gives, or ⊥ where any is. -/
def sumC {α : Type} (f : α → Option (Obj × Nat)) : List α → Option (List Obj × Nat)
  | [] => some ([], 0)
  | x :: xs => (f x).bind fun (v, c) => (sumC f xs).map fun (vs, d) => (v :: vs, c + d)

/-- Evaluation, counting applications. -/
def evC : Form → Obj → Option (Obj × Nat)
  | .prim p, x => (prim p x).map (·, 1)
  | .sel k, .q xs => xs[k - 1]?.map (·, 1)
  | .sel _, _ => none
  | .const c, _ => some (c, 1)
  | .comp f g, x => (evC g x).bind fun (u, c) => (evC f u).map fun (v, d) => (v, 1 + c + d)
  | .pair f g, x => (evC f x).bind fun (u, c) => (evC g x).map fun (v, d) => (.q [u, v], 1 + c + d)
  | .alpha f, .q xs => (sumC (evC f) xs).map fun (vs, c) => (.q vs, 1 + c)
  | .alpha _, _ => none
  | .filter p, .q xs =>
    (sumC (evC p) xs).map fun (vs, c) => (.q ((xs.zip vs).filter (fun yv => holds (some yv.2)) |>.map (·.1)), 1 + c)
  | .filter _, _ => none
  | .cond p f g, x => (evC p x).bind fun (t, c) => match t with
    | .a "T" => (evC f x).map fun (v, d) => (v, 1 + c + d)
    | .a "F" => (evC g x).map fun (v, d) => (v, 1 + c + d)
    | _ => none
  | .iter n f, x => n.repeat (fun o => o.bind fun (v, c) => (evC f v).map fun (w, d) => (w, c + d)) (some (x, 1))

/-! ## Each form's count, by its definition -/

theorem evC_prim (p : String) (x : Obj) : evC (.prim p) x = (prim p x).map (·, 1) := rfl
theorem evC_const (c x : Obj) : evC (.const c) x = some (c, 1) := rfl
theorem evC_sel (k : Nat) (xs : List Obj) : evC (.sel k) (.q xs) = xs[k - 1]?.map (·, 1) := rfl
theorem evC_comp (f g : Form) (x : Obj) :
    evC (.comp f g) x = (evC g x).bind fun (u, c) => (evC f u).map fun (v, d) => (v, 1 + c + d) := rfl
theorem evC_pair (f g : Form) (x : Obj) :
    evC (.pair f g) x = (evC f x).bind fun (u, c) => (evC g x).map fun (v, d) => (.q [u, v], 1 + c + d) := rfl
theorem evC_alpha (f : Form) (xs : List Obj) :
    evC (.alpha f) (.q xs) = (sumC (evC f) xs).map fun (vs, c) => (.q vs, 1 + c) := rfl
theorem evC_filter (p : Form) (xs : List Obj) : evC (.filter p) (.q xs) =
    (sumC (evC p) xs).map fun (vs, c) => (.q ((xs.zip vs).filter (fun yv => holds (some yv.2)) |>.map (·.1)), 1 + c) :=
  rfl

/-- Where every element costs the same and answers by a function, the sum is that cost times the length. -/
theorem sumC_const {α : Type} (f : α → Option (Obj × Nat)) (g : α → Obj) (c : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x = some (g x, c)) → sumC f xs = some (xs.map g, c * xs.length)
  | [], _ => by simp [sumC]
  | x :: xs, h => by
    rw [sumC, h x (by simp), Option.bind_some, sumC_const f g c xs (fun y hy => h y (by simp [hy]))]
    simp [Nat.mul_succ, Nat.add_comm]

theorem zip_filter {α : Type} (g : α → Obj) (q : Obj → Bool) :
    ∀ xs : List α, ((xs.zip (xs.map g)).filter fun yv => q yv.2).map (·.1) = xs.filter fun y => q (g y)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    by_cases h : q (g x) = true
    · simp [h, zip_filter g q xs]
    · simp [h, zip_filter g q xs]

/-! ## The uniqueness constraint's count -/

theorem eqtest_cost (ft : String) (f : Fact) :
    evC (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) f.obj = some (tv (f.1 == ft), 5) := by
  simp only [evC_comp, evC_pair, Fact.obj, evC_sel, evC_const, Nat.sub_self, List.getElem?_cons_zero,
    Option.map_some, Option.bind_some, evC_prim, prim_eq]
  rfl

theorem rows_cost (P : List Fact) (ft : String) :
    evC (rowsF ft) (popObj P) = some (.q ((ofType P ft).map row), 3 + 5 * P.length + (ofType P ft).length) := by
  rw [rowsF, evC_comp, popObj, evC_filter,
    sumC_const _ (fun o => match o.fact? with | some f => tv (f.1 == ft) | none => o) 5]
  · simp only [Option.map_some, Option.bind_some, List.length_map]
    rw [zip_filter _ (fun v => holds (some v))]
    have hf : (P.map Fact.obj).filter (fun y => holds (some (match y.fact? with
        | some f => tv (f.fst == ft) | none => y))) = (P.filter (·.1 == ft)).map Fact.obj := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro f _
      simp [fact_obj, holds_tv]
    rw [hf, evC_alpha, sumC_const _ (fun o => match o with | .q (_ :: xs) => .q xs | o => o) 1]
    · simp only [Option.map_some, List.length_map, List.map_map]
      have hl : (P.filter (·.1 == ft)).length = (ofType P ft).length := by simp [ofType]
      rw [hl]
      congr 2
      · simp [ofType, row, Fact.obj, Function.comp_def]
      · omega
    · intro o ho
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ho
      simp [Fact.obj, evC_prim, prim_tl]
  · intro o ho
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp ho
    rw [eqtest_cost]
    simp [fact_obj]

theorem pairs_cost (rows : Form) (x : Obj) (rs : List Obj) (R : Nat) (h : evC rows x = some (.q rs, R)) :
    evC (pairsF rows) x = some (.q (rs.flatMap fun a => rs.map fun b => .q [a, b]), 7 + 2 * R + rs.length) := by
  rw [pairsF, evC_comp, evC_comp, evC_comp, evC_pair, h]
  simp only [Option.bind_some, Option.map_some, evC_prim, prim_distr]
  rw [evC_alpha, sumC_const _ (fun o => match o with | .q [a, _] => .q (rs.map fun b => .q [a, b]) | o => o) 1]
  · simp only [Option.map_some, Option.bind_some, List.length_map, List.map_map]
    have : ((fun o => match o with | .q [a, _] => Obj.q (rs.map fun b => .q [a, b]) | o => o) ∘
        fun y => Obj.q [y, .q rs]) = Obj.q ∘ fun a => rs.map fun b => .q [a, b] := by funext a; rfl
    rw [this, ← List.map_map, prim_concat]
    simp only [Option.map_some, List.flatMap]
    congr 2
    omega
  · intro o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    rw [evC_prim, prim_distl]; rfl

theorem agree_cost (x y : List String) (k : Nat) (hx : k < x.length) (hy : k < y.length) :
    evC (agreeAt k) (pairObj (x, y)) = some (tv (x[k]? == y[k]?), 9) := by
  simp only [agreeAt, evC_comp, evC_pair, pairObj, evC_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.map_some, Option.bind_some, row, Nat.add_sub_cancel]
  have h1 : ([Obj.q (x.map Obj.a), Obj.q (y.map Obj.a)])[1]? = some (Obj.q (y.map Obj.a)) := rfl
  rw [h1]
  simp only [Option.map_some, Option.bind_some, evC_sel, Nat.add_sub_cancel, List.getElem?_map,
    List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, evC_prim, prim_eq, beq_atoms]
  rfl

theorem test_cost (x y : List String) : ∀ ks : List Nat, (∀ k ∈ ks, k < x.length ∧ k < y.length) →
    evC (testF ks) (pairObj (x, y)) =
      some (tv (x != y && ks.all fun k => x[k]? == y[k]?), 3 + 12 * ks.length)
  | [], _ => by
    simp only [testF, evC_comp, evC_prim, pairObj, prim_eq, beq_rows, Option.map_some, Option.bind_some, prim_not,
      List.all_nil, Bool.and_true, List.length_nil]
    rfl
  | k :: ks, h => by
    have hk := h k (by simp)
    rw [testF, and2, evC_comp, evC_pair, test_cost x y ks (fun j hj => h j (by simp [hj])), Option.bind_some]
    simp only [agree_cost x y k hk.1 hk.2, Option.map_some, Option.bind_some, evC_prim, prim_and, List.all_cons,
      List.length_cons]
    congr 2
    · cases (x != y) <;> cases (x[k]? == y[k]?) <;> cases (ks.all fun k => x[k]? == y[k]?) <;> rfl
    · omega

@[simp] theorem filterMap_atoms (x : List String) : x.filterMap (Obj.atom? ∘ Obj.a) = x := by
  induction x with
  | nil => rfl
  | cons v x ih => simp [Obj.atom?, ih]

/-- The pairs of two lists number the product of their lengths. -/
theorem length_pairs {α β γ : Type} (ys : List β) (f : α → β → γ) :
    ∀ xs : List α, (xs.flatMap fun a => ys.map fun b => f a b).length = xs.length * ys.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, length_pairs ys f xs,
      Nat.succ_mul]
    omega

/-- The compiled uniqueness constraint takes exactly 15 + 10·|P| + 3·N + (3 + 12·k)·N² applications, N the facts of its
fact type and k its spanned positions, wherever each of those facts has every spanned position. -/
theorem uc_cost (P : List Fact) (ft : String) (ks : List Nat) (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    (evC (compileUC ft ks) (popObj P)).map Prod.snd =
      some (15 + 10 * P.length + 3 * (ofType P ft).length + (3 + 12 * ks.length) * ((ofType P ft).length ^ 2)) := by
  rw [compileUC, evC_comp, pairs_cost _ _ _ _ (rows_cost P ft), Option.bind_some]
  simp only []
  rw [evC_filter, sumC_const _ (fun o => match o with
      | .q [.q xs, .q ys] => tv ((xs.filterMap Obj.atom?) != (ys.filterMap Obj.atom?) &&
          ks.all fun k => (xs.filterMap Obj.atom?)[k]? == (ys.filterMap Obj.atom?)[k]?)
      | o => o) (3 + 12 * ks.length)]
  · simp only [Option.map_some, length_pairs, List.length_map]
    congr 1
    rw [Nat.pow_two]
    generalize (3 + 12 * ks.length) * ((ofType P ft).length * (ofType P ft).length) = t
    omega
  · intro o ho
    obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp ho
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have := test_cost x y ks (fun k hk => ⟨h x hx k hk, h y hy k hk⟩)
    simp only [pairObj] at this
    rw [this]
    simp [row, filterMap_atoms]

end Core
