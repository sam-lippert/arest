import LambdaHost.Core.FP
/-
A DERIVATION RULE COMPILED INTO BACKUS'S FORMS. The paper's derivation rule is a role path projected onto a derived
fact type (Definition 6), Codd's natural composition (1970, 2.1.4). The rule "A r C if A p B and B q C" compiles to a
form (compileJoin): the facts of p paired with the facts of q, kept where p's second role is q's first, each pair
projected to the fact ⟨r, a, c⟩ of p's first role and q's second, the shape of any fact. Over a population whose facts
of p and q are binary it answers exactly the facts the rule derives in one step (join_correct).
-/
namespace Core

/-- Every pair of a fact of one list and a fact of another. -/
def pairs2F (xs ys : Form) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.comp (.prim "distr") (.pair xs ys)))

theorem pairs2_correct (xs ys : Form) (x : Obj) (as bs : List Obj) (hx : evF xs x = some (.q as))
    (hy : evF ys x = some (.q bs)) :
    evF (pairs2F xs ys) x = some (.q (as.flatMap fun a => bs.map fun b => .q [a, b])) := by
  rw [pairs2F, evF_comp, evF_comp, evF_comp, evF_pair, hx, hy]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, evF_alpha,
    mapM_some (evF (.prim "distl")) (fun o => match o with | .q [a, _] => .q (bs.map fun b => .q [a, b]) | o => o)]
  · rw [Option.map_some, Option.bind_some, List.map_map]
    have : ((fun o => match o with | .q [a, _] => Obj.q (bs.map fun b => .q [a, b]) | o => o) ∘
        fun y => Obj.q [y, .q bs]) = Obj.q ∘ fun a => bs.map fun b => .q [a, b] := by
      funext a; rfl
    rw [this, ← List.map_map, evF_prim, prim_concat, List.flatMap]
  · intro o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    exact (evF_prim _ _).trans (prim_distl a bs)

/-- The join test: p's second role is q's first. -/
def joinTest : Form := .comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 1) (.sel 2)))

/-- The projection: a fact of r of p's first role and q's second, shaped as any fact is, ⟨r, a, c⟩. -/
def project (r : String) : Form :=
  .comp (.prim "apndl") (.pair (.const (.a r)) (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2))))

/-- The compiled rule "A r C if A p B and B q C": the derived facts, each ⟨r, ⟨a, c⟩⟩. -/
def compileJoin (p q r : String) : Form :=
  .comp (.alpha (project r)) (.comp (.filter joinTest) (pairs2F (rowsF p) (rowsF q)))

/-- A binary fact as two values. -/
def Binary (P : List Fact) (ft : String) : Prop := ∀ v ∈ ofType P ft, v.length = 2

/-- What it should derive: for each fact ⟨a, b⟩ of p and ⟨b', c⟩ of q with b = b', the pair ⟨a, c⟩. -/
def joinSpec (P : List Fact) (p q : String) : List (String × String) :=
  (ofType P p).flatMap fun x => (ofType P q).filterMap fun y =>
    match x, y with
    | [a, b], [b', c] => if b == b' then some (a, c) else none
    | _, _ => none

/-- A derived fact as the object the rule answers: the fact ⟨r, a, c⟩. -/
def derived (r : String) (ac : String × String) : Obj := Fact.obj (r, [ac.1, ac.2])

theorem test_pair (a b b' c : String) :
    holds (evF joinTest (.q [row [a, b], row [b', c]])) = (b == b') := by
  simp [joinTest, evF_comp, evF_pair, row, evF_sel, evF_prim, prim_eq, beq_atoms, holds_tv]

theorem proj_pair (r a b b' c : String) :
    evF (project r) (.q [row [a, b], row [b', c]]) = some (derived r (a, c)) := by
  simp only [project, evF_comp, evF_pair, row, List.map_cons, List.map_nil, evF_sel, evF_const, Nat.sub_self,
    List.getElem?_cons_zero, Option.bind_some, Nat.add_one_sub_one]
  have h1 : ([Obj.q [Obj.a a, Obj.a b], Obj.q [Obj.a b', Obj.a c]])[1]? = some (Obj.q [Obj.a b', Obj.a c]) := rfl
  have h2 : ([Obj.a b', Obj.a c])[1]? = some (Obj.a c) := rfl
  simp only [h1, Option.bind_some, evF_sel, Nat.add_one_sub_one, h2]
  rw [evF_prim, prim_apndl]
  rfl

/-- One fact of p against every fact of q. -/
theorem join_row (r a b : String) : ∀ ys : List (List String), (∀ y ∈ ys, y.length = 2) →
    (((ys.map row).map fun o => Obj.q [row [a, b], o]).filter fun o => holds (evF joinTest o)).mapM (evF (project r)) =
      some ((ys.filterMap fun y => match [a, b], y with
        | [a, b], [b', c] => if b == b' then some (a, c) else none
        | _, _ => none).map (derived r))
  | [], _ => rfl
  | y :: ys, h => by
    have hy := h y (by simp)
    have ih := join_row r a b ys (fun z hz => h z (by simp [hz]))
    match y, hy with
    | [b', c], _ =>
      simp only [List.map_cons, List.filter_cons, test_pair]
      by_cases hb : (b == b') = true
      · simp only [hb, ite_true, List.mapM_cons, proj_pair, ih, List.filterMap_cons]
        rfl
      · simp only [hb, Bool.false_eq_true, ite_false, ih, List.filterMap_cons]

theorem mapM_append_opt {α β : Type} (f : α → Option β) (xs ys : List α) :
    (xs ++ ys).mapM f = (xs.mapM f).bind fun as => (ys.mapM f).map (as ++ ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.mapM_cons, ih]
    cases f x <;> cases xs.mapM f <;> cases ys.mapM f <;> rfl

/-- Every fact of p against every fact of q. -/
theorem join_rows (r : String) : ∀ xs ys : List (List String), (∀ x ∈ xs, x.length = 2) → (∀ y ∈ ys, y.length = 2) →
    (((xs.map row).flatMap fun a => (ys.map row).map fun b => Obj.q [a, b]).filter fun o => holds (evF joinTest o)).mapM
      (evF (project r)) =
      some ((xs.flatMap fun x => ys.filterMap fun y => match x, y with
        | [a, b], [b', c] => if b == b' then some (a, c) else none
        | _, _ => none).map (derived r))
  | [], _, _, _ => rfl
  | x :: xs, ys, hx, hy => by
    have hl := hx x (by simp)
    have ih := join_rows r xs ys (fun z hz => hx z (by simp [hz])) hy
    match x, hl with
    | [a, b], _ =>
      simp only [List.map_cons, List.flatMap_cons, List.filter_append, mapM_append_opt]
      rw [show ((ys.map row).map fun b' => Obj.q [row [a, b], b']) = (ys.map row).map fun o => Obj.q [row [a, b], o]
        from rfl, join_row r a b ys hy, ih]
      simp [List.map_append]

theorem join_correct (P : List Fact) (p q r : String) (hp : Binary P p) (hq : Binary P q) :
    evF (compileJoin p q r) (popObj P) = some (.q ((joinSpec P p q).map (derived r))) := by
  rw [compileJoin, evF_comp, evF_comp, pairs2_correct _ _ _ _ _ (rows_correct P p) (rows_correct P q),
    Option.bind_some, evF_filter _ _ (by
      intro y hy
      obtain ⟨_, ha, hyb⟩ := List.mem_flatMap.mp hy
      obtain ⟨_, hb, rfl⟩ := List.mem_map.mp hyb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      match x, z, hp x hx, hq z hz with
      | [a, b], [b', c], _, _ =>
        simp [joinTest, evF_comp, evF_pair, row, evF_sel, evF_prim, prim_eq]),
    Option.bind_some, evF_alpha, join_rows r _ _ hp hq]
  rfl

end Core
