import Ast.Says.Sequences
/-! What a path says: the statement that is behind it, in Codd's relational calculus, and that what runs gives just the ways in
which it holds (Codd 1972, the reduction of the calculus to the algebra). -/
namespace Ast
open Sq

mutual
/-- An object as a host keeps it. -/
def Obj.toOb : Obj → Ob
  | .atom s => .ofText s
  | .seq xs => .ofList (toObs xs)
def toObs : List Obj → List Ob
  | [] => []
  | x :: xs => x.toOb :: toObs xs
end
mutual
theorem den_toOb : ∀ x : Obj, x.toOb.den = x
  | .atom s => by simp [Obj.toOb]
  | .seq xs => by simp [Obj.toOb, den_toObs xs]
theorem den_toObs : ∀ xs : List Obj, (toObs xs).map Ob.den = xs
  | [] => rfl
  | x :: xs => by simp [toObs, den_toOb x, den_toObs xs]
end

/-- A value for each variable. -/
abbrev Env := Nat → Obj
/-- What a term means: the value of the variable, or the constant. -/
def mean (env : Env) : Obj → Obj
  | .atom s => env (Obj.atom s).number
  | t => t.part 2

/-- What a state holds: the object that each name stands for, the rows of each relation, and the population. A population is
its characteristic function: `P f xs` says that the fact of these values is one of `f`. -/
structure Meaning where
  look : Obj → Obj
  rows : Obj → Obj → Prop
  P : Obj → List Obj → Prop

def Obj.kind (x : Obj) : String := (x.part 1).shown

/-- The kinds of legs that say how much there is of something. -/
abbrev Amount (kind : String) : Prop := kind = "count" ∨ kind = "sum" ∨ kind = "min" ∨ kind = "max"
/-- The kinds of legs that speak of the facts of a name, and not of a path of their own. -/
abbrev Own (kind : String) : Prop := kind ≠ "none" ∧ kind ≠ "other" ∧ ¬ Amount kind
/-- What so many rows come to: how many there are of them, or the sum, the least or the greatest of what stands first in them. -/
def Comes (kind : String) (l : List (List Obj)) (r : Obj) : Prop :=
  if kind = "count" then r = .atom (toString l.length)
  else if kind = "sum" then ∃ v ∈ sumOf ((l.map (·.headD .nil)).map Obj.shown), r = v.den
  else if kind = "min" then r ∈ l.map (·.headD .nil) ∧ ∀ x ∈ l.map (·.headD .nil), before x.toOb r.toOb = false
  else r ∈ l.map (·.headD .nil) ∧ ∀ x ∈ l.map (·.headD .nil), before r.toOb x.toOb = false

mutual
/-- That a leg holds of these values. -/
def Holds (M : Meaning) : Obj → Env → Prop
  | .seq [h, .seq a, .seq b], env =>
    if (M.look h).kind = "none" then ¬ ∃ env', (∀ v ∈ b, mean env' v = mean env v) ∧ HoldAll M a env'
    else if (M.look h).kind = "other" then a.map (mean env) ≠ b.map (mean env)
    else M.P h [mean env (.seq a), mean env (.seq b)]
  | .seq [h, r, .seq over, .seq a, .seq b, c], env =>
    if Amount (M.look h).kind then ∃ l : List (List Obj), l.Nodup
        ∧ (∀ x, x ∈ l ↔ ∃ env', (∀ v ∈ b, mean env' v = mean env v) ∧ HoldAll M a env' ∧ x = over.map (mean env'))
        ∧ Comes (M.look h).kind l (mean env r)
    else M.P h [mean env r, mean env (.seq over), mean env (.seq a), mean env (.seq b), mean env c]
  | .seq (h :: ts), env => M.P h (ts.map (mean env))
  | _, _ => False
/-- That all legs of a path hold of the same values. -/
def HoldAll (M : Meaning) : List Obj → Env → Prop
  | [], _ => True
  | leg :: legs, env => Holds M leg env ∧ HoldAll M legs env
end

theorem holdAll_iff (M : Meaning) (path : List Obj) (env : Env) : HoldAll M path env ↔ ∀ leg ∈ path, Holds M leg env := by
  induction path with
  | nil => simp [HoldAll]
  | cons leg legs ih => simp [HoldAll, ih]

/-- A leg of a fact type says that the fact is in the population. -/
theorem holds_fact (M : Meaning) (h : Obj) (ts : List Obj) (env : Env) (k : Own (M.look h).kind) :
    Holds M (.seq (h :: ts)) env ↔ M.P h (ts.map (mean env)) := by
  obtain ⟨k1, k2, k3⟩ := k
  unfold Holds
  split <;> simp_all [Amount]

/-! ### Which population a state has -/

open Classical in
/-- The value in the columns of a role, where none of them is empty. -/
noncomputable def colOf (row c : Obj) : Obj := match c with
  | .atom s => row.part (Obj.atom s).number
  | .seq cs => if ∃ c ∈ cs, row.part c.number = .nil then .nil else .seq (cs.map fun c => row.part c.number)

/-- That a row says something in this column: it is not empty there, or has the value that says so. -/
def Full (own flag row : Obj) : Prop := own.isAtom = true → (flag = .nil → row.part own.number ≠ .nil) ∧ (flag ≠ .nil → row.part own.number = flag)
/-- ⟨fact, relation, ⟨column, …⟩, own columns, name, flag⟩: a row has the fact of its columns, unless one of them is empty or its own says nothing. -/
def FactSays (M : Meaning) (o : Obj) (xs : List Obj) : Prop :=
  ∃ row, M.rows (o.part 2) row ∧ xs = (o.part 3).items.map (colOf row) ∧ (∀ x ∈ xs, x ≠ .nil)
    ∧ Full ((o.part 4).part 1) (o.part 6) row
/-- ⟨rule, head, path, …⟩: a rule is the definition of a predicate. The fact is one where some values of the variables make the
head of it and all legs of the path hold. -/
def RuleSays (M : Meaning) (o : Obj) (xs : List Obj) : Prop :=
  ∃ env, xs = (o.part 2).items.map (mean env) ∧ ∀ leg ∈ (o.part 3).items, Holds M leg env
def AnySays (M : Meaning) (o : Obj) (xs : List Obj) : Prop := ∃ x ∈ o.items.tail, M.P x xs
def TypeSays (M : Meaning) (o : Obj) (xs : List Obj) : Prop :=
  ∃ x, xs = [x] ∧ x ≠ .nil ∧ ∃ p ∈ o.items.tail, ∃ row, M.rows (p.part 1) row ∧ x = colOf row (p.part 2)
    ∧ Full (p.part 3) (p.part 4) row
/-- ⟨precedes, a, b⟩: a predicate that every state has, that of the order of values. -/
def PrecedesSays (xs : List Obj) : Prop := ∃ a b, xs = [a, b] ∧ before a.toOb b.toOb = true
/-- ⟨function, name⟩: another one, by which a function is a predicate too. What fills the first role is what the function makes of the texts that fill the
others; a test has none to fill, and passes what fills them all. -/
def FunctionSays (o : Obj) (xs : List Obj) : Prop :=
  if tests (Obj.seq o.items.tail).toOb = true then ∃ v, figure (Obj.seq o.items.tail).toOb (xs.map Obj.shown) = some v
  else ∃ x ts v, xs = x :: ts ∧ figure (Obj.seq o.items.tail).toOb (ts.map Obj.shown) = some v ∧ x = v.den

/-- That no fact type depends on itself. -/
def Plain (w : World) : Prop := ∀ h : Ob, h.atomic = true → (w.look h).kind ≠ "least" ∧ (w.look h).kind ≠ "asked"

/-- The population of a state, as far as its rules can be worked out: a fact of a type is one that its rows say is stated, and one
of a rule is one that its definition admits. -/
structure Populated (w : World) (M : Meaning) (able : List Ob → Ob → Option Ob) : Prop where
  fact : ∀ h, (M.look h).kind = "fact" → ∀ xs, M.P h xs ↔ FactSays M (M.look h) xs
  type : ∀ h, (M.look h).kind = "type" → ∀ xs, M.P h xs ↔ TypeSays M (M.look h) xs
  less : ∀ h, (M.look h).kind = "precedes" → ∀ xs, M.P h xs ↔ PrecedesSays xs
  function : ∀ h, (M.look h).kind = "function" → ∀ xs, M.P h xs ↔ FunctionSays (M.look h) xs
  rule : ∀ h : Ob, (w.look h).kind = "rule" → ∀ q after, able ((w.look h).part 3).items q = some after →
    ∀ xs, M.P h.den xs ↔ RuleSays M (w.look h).den xs
  any : ∀ h : Ob, (w.look h).kind = "any" → ∀ ts q, goodTerms ts = true →
    (∀ x ∈ (w.look h).items.tail, ∃ after, able [.ofList (x :: ts)] q = some after) →
    ∀ env, M.P h.den ((ts.map Ob.den).map (mean env)) ↔ AnySays M (w.look h).den ((ts.map Ob.den).map (mean env))

/-- That a world is kept as the state says: a name gives the object it stands for, and a restriction the rows that agree. -/
structure Keeps (w : World) (M : Meaning) : Prop where
  look : ∀ h : Ob, (w.look h).den = M.look h.den
  some : ∀ t cs vs, ∀ c ∈ (w.file.at' t).asStore.restrict cs vs, M.rows t.den (c.part 3).den
  all : ∀ t cs vs row, M.rows t.den row → (∀ p ∈ cs.zip vs, (row.part p.1.number) = p.2.den) →
    ∃ c ∈ (w.file.at' t).asStore.restrict cs vs, (c.part 3).den = row

/-! ### Ways -/

/-- A way agrees with values where it says what the value is, or says nothing. -/
def Agrees (e : Ob) (env : Env) : Prop := ∀ i, i ≠ 0 → (e.part i).den ≠ .nil → (e.part i).den = env i
/-- Two ways in which the same is known. -/
def Alike (e q : Ob) : Prop := ∀ i, (e.part i).isNil = (q.part i).isNil

theorem mean_den (env : Env) (t : Ob) : mean env t.den = if t.atomic then env t.number else (t.part 2).den := by
  rw [← Ob.den_number, ← Ob.atomic_den, Ob.den_part]
  cases t.den <;> simp [mean, Obj.isAtom]

theorem part_ofList (xs : List Ob) (i : Nat) : (Ob.ofList xs).part i = if i = 0 then .nil else xs.getD (i - 1) .nil := by
  simp [Ob.part, Ob.ofList, Ob.items]

theorem put_part (i : Nat) (v : Ob) (xs : List Ob) (hi : i ≠ 0) (j : Nat) :
    ((Ob.ofList (put i v xs)).part j) = if j = i then v else (Ob.ofList xs).part j := by
  rw [part_ofList, part_ofList]
  induction i generalizing xs j with
  | zero => exact absurd rfl hi
  | succ i ih =>
    cases i with
    | zero =>
      cases xs with
      | nil => rcases j with _ | _ | j <;> simp [put]
      | cons x xs => rcases j with _ | _ | j <;> simp [put]
    | succ i =>
      have := fun xs j => ih xs (by omega) j
      cases xs with
      | nil =>
        rcases j with _ | _ | j
        · simp
        · simp [put]
        · have := this [] (j + 1)
          simp only [put, List.getD_cons_succ, Nat.add_one_sub_one, Nat.succ_ne_zero, ite_false] at this ⊢
          simpa using this
      | cons x xs =>
        rcases j with _ | _ | j
        · simp
        · simp [put]
        · have := this xs (j + 1)
          simp only [put, List.getD_cons_succ, Nat.add_one_sub_one, Nat.succ_ne_zero, ite_false] at this ⊢
          simpa using this

theorem ofList_items (e : Ob) (i : Nat) : (Ob.ofList e.items).part i = e.part i := by simp [Ob.part, Ob.ofList, Ob.items]

theorem goodTerm_iff (t : Ob) : goodTerm t = true ↔ (t.atomic = true → t.number ≠ 0) ∧ (t.atomic = false → (t.part 1).den = .atom "CONST" ∧ (t.part 2).den ≠ .nil) := by
  unfold goodTerm
  cases t.atomic <;> simp [← Ob.isNil_iff, ← Ob.is_iff]

theorem value_part (t e : Ob) : value t e = if t.atomic then e.part t.number else t.part 2 := rfl

/-- What a way says of a term is what the term means, where it says something. -/
theorem value_mean {e : Ob} {env : Env} (a : Agrees e env) {t : Ob} (g : goodTerm t = true) (k : (value t e).den ≠ .nil) :
    (value t e).den = mean env t.den := by
  rw [mean_den, value_part] at *
  split at * <;> simp_all
  exact a _ (((goodTerm_iff t).1 g).1 (by assumption)) k

theorem alike_value {e q : Ob} (h : Alike e q) (t : Ob) : (value t e).isNil = (value t q).isNil := by
  rw [value_part, value_part]; split
  · exact h _
  · rfl
theorem alike_known {e q : Ob} (h : Alike e q) (t : Ob) : isKnown e t = isKnown q t := by simp [isKnown, alike_value h t]
theorem known_iff (e t : Ob) : isKnown e t = true ↔ (value t e).den ≠ .nil := by simp [isKnown, ← Ob.isNil_iff]


/-- Whether a way says anything of a variable. -/
def Has (e : Ob) (i : Nat) : Prop := (e.part i).den ≠ .nil
theorem alike_iff {e q : Ob} : Alike e q ↔ ∀ i, Has e i ↔ Has q i := by
  constructor
  · intro h i; simp [Has, ← Ob.isNil_iff, h i]
  · intro h i
    have := h i
    simp only [Has, ne_eq, ← Ob.isNil_iff] at this
    cases a : (e.part i).isNil <;> cases b : (q.part i).isNil <;> simp_all

theorem has_zero (e : Ob) : ¬ Has e 0 := by simp [Has, Ob.part]

/-- One value for a term: the ways that it leaves are those in which the term means the value. -/
theorem bind_says (e t v : Ob) (g : goodTerm t = true) :
    match bind (some e) t v with
    | some e' => (∀ env, Agrees e' env ↔ Agrees e env ∧ (v.den ≠ .nil → mean env t.den = v.den))
        ∧ ∀ i, Has e' i ↔ Has e i ∨ (v.den ≠ .nil ∧ t.atomic = true ∧ t.number = i)
    | none => ∀ env, Agrees e env → v.den ≠ .nil ∧ mean env t.den ≠ v.den := by
  simp only [bind]
  have g' := (goodTerm_iff t).1 g
  by_cases hv : v.den = .nil
  · simp [(Ob.isNil_iff v).2 hv, hv]
  have hv' : v.isNil = false := by simpa [← Ob.isNil_iff] using hv
  simp only [hv', Bool.false_or]
  by_cases h1 : (value t e == v) = true
  · rw [if_pos h1]
    have h1 := (Ob.beq_iff _ _).1 h1
    refine ⟨fun env => ⟨fun a => ⟨a, fun _ => ?_⟩, fun a => a.1⟩, fun i => ⟨.inl, ?_⟩⟩
    · rw [← value_mean a g (h1 ▸ hv), h1]
    · rintro (h | ⟨-, ta, rfl⟩)
      · exact h
      · rw [value_part, if_pos ta] at h1
        simpa [Has, h1] using hv
  rw [if_neg h1]
  have h1 : (value t e).den ≠ v.den := by simpa using h1
  by_cases h2 : ((value t e).isNil && t.atomic) = true
  · rw [if_pos h2]
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h2, ta⟩ := h2
    rw [Ob.isNil_iff, value_part, if_pos ta] at h2
    have hn := g'.1 ta
    have parts : ∀ j, (Ob.ofList (put t.number v e.items)).part j = if j = t.number then v else e.part j := by
      intro j; rw [put_part _ _ _ hn, ofList_items]
    constructor
    · intro env
      rw [mean_den, if_pos ta]
      constructor
      · intro a
        refine ⟨fun i hi k => ?_, fun _ => ?_⟩
        · have := a i hi
          rw [parts] at this
          split at this
          · rename_i e1; exact absurd (e1 ▸ h2) k
          · exact this k
        · have := a t.number hn
          rw [parts, if_pos rfl] at this
          exact (this hv).symm
      · rintro ⟨a, h⟩ i hi k
        rw [parts] at k ⊢
        split
        · rename_i e1; rw [e1, h hv]
        · rename_i e1; rw [if_neg e1] at k; exact a i hi k
    · intro i
      simp only [Has, parts]
      constructor
      · intro k; split at k
        · rename_i e1; exact .inr ⟨hv, ta, e1.symm⟩
        · exact .inl k
      · rintro (k | ⟨-, -, e1⟩)
        · split
          · exact hv
          · exact k
        · rw [if_pos e1.symm]; exact hv
  · rw [if_neg h2]
    intro env a
    refine ⟨hv, ?_⟩
    have k : (value t e).den ≠ .nil := by
      intro k
      rw [← Ob.isNil_iff] at k
      rw [k, Bool.true_and] at h2
      have ta : t.atomic = false := by simpa using h2
      rw [value_part, ta] at k
      exact (g'.2 ta).2 ((Ob.isNil_iff _).1 (by simpa using k))
    rw [← value_mean a g k]
    exact h1

theorem unify_none (ts vs : List Ob) : unify none ts vs = none := by
  induction ts generalizing vs with
  | nil => simp [unify]
  | cons t ts ih => cases vs <;> simp [unify, bind, ih]

/-- Values for several terms at once. -/
theorem unify_says (ts vs : List Ob) (e : Ob) (g : ∀ t ∈ ts, goodTerm t = true) :
    match unify (some e) ts vs with
    | some e' => (∀ env, Agrees e' env ↔ Agrees e env ∧ ∀ p ∈ ts.zip vs, p.2.den ≠ .nil → mean env p.1.den = p.2.den)
        ∧ ∀ i, Has e' i ↔ Has e i ∨ ∃ p ∈ ts.zip vs, p.2.den ≠ .nil ∧ p.1.atomic = true ∧ p.1.number = i
    | none => ∀ env, Agrees e env → ∃ p ∈ ts.zip vs, p.2.den ≠ .nil ∧ mean env p.1.den ≠ p.2.den := by
  induction ts generalizing vs e with
  | nil => simp [unify]
  | cons t ts ih =>
    cases vs with
    | nil => simp [unify]
    | cons v vs =>
      rw [unify]
      have b := bind_says e t v (g t (.head _))
      cases h : bind (some e) t v with
      | none =>
        rw [h] at b
        rw [unify_none]
        exact fun env a => ⟨(t, v), by simp, b env a⟩
      | some e1 =>
        rw [h] at b
        have u := ih vs e1 (fun t h => g t (.tail _ h))
        cases h' : unify (some e1) ts vs with
        | none =>
          rw [h'] at u
          intro env a
          by_cases m : v.den ≠ .nil → mean env t.den = v.den
          · obtain ⟨p, hp, k⟩ := u env ((b.1 env).2 ⟨a, m⟩)
            exact ⟨p, by simp [hp], k⟩
          · exact ⟨(t, v), by simp, by simpa using m⟩
        | some e2 =>
          rw [h'] at u
          constructor
          · intro env
            rw [u.1, b.1, and_assoc]
            simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
          · intro i
            rw [u.2, b.2]
            simp only [List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem has_mark (ts : List Ob) (e : Ob) (g : ∀ t ∈ ts, t.atomic = true → t.number ≠ 0) (i : Nat) :
    Has (mark ts e) i ↔ Has e i ∨ ∃ t ∈ ts, t.atomic = true ∧ t.number = i := by
  simp only [mark, fold_eq]
  induction ts generalizing e with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih _ fun t h => g t (.tail _ h)]
    split
    · rename_i ta
      have n := g t (.head _) ta
      simp only [Has, put_part _ _ _ n, ofList_items, List.mem_cons, exists_eq_or_imp]
      by_cases e1 : i = t.number
      · simp [e1, ta]
      · simp [e1, Ne.symm e1]
    · rename_i ta
      simp [ta]

/-- What working out a leg from one way is to give: the ways in which the leg holds too, and in each of them the same is known. -/
def Gives (M : Meaning) (found : List Ob) (e : Ob) (leg : Obj) (q : Ob) : Prop :=
  (∀ env, (∃ e' ∈ found, Agrees e' env) ↔ Agrees e env ∧ Holds M leg env) ∧ ∀ e' ∈ found, Alike e' q

theorem mem_variables (ts : List Ob) (i : Nat) :
    (∃ t ∈ variables ts, t.atomic = true ∧ t.number = i) ↔ ∃ t ∈ ts, t.atomic = true ∧ t.number = i := by
  simp only [variables, keep_eq]
  constructor
  · rintro ⟨t, h, k⟩
    exact ⟨t, (List.mem_filter.1 (mem_of_distinct h)).1, k⟩
  · rintro ⟨t, h, a, k⟩
    obtain ⟨u, hu, e⟩ := distinct_has (List.mem_filter.2 ⟨h, a⟩)
    exact ⟨u, hu, by rw [← Ob.atomic_den, e, Ob.atomic_den, a], by rw [← Ob.den_number, e, Ob.den_number, k]⟩

/-- The natural join of one way with the facts of a name. -/
theorem join_says {M : Meaning} {e q : Ob} {h : Obj} {ts : List Ob} {facts : List Ob}
    (g : ∀ t ∈ ts, goodTerm t = true) (al : Alike e q)
    (k : Own (M.look h).kind)
    (sound : ∀ v ∈ facts, v.items.length = ts.length ∧ (∀ x ∈ v.items, x.den ≠ .nil) ∧ M.P h (v.items.map Ob.den))
    (complete : ∀ env, Agrees e env → M.P h (ts.map fun t => mean env t.den) →
      ∃ v ∈ facts, v.items.map Ob.den = ts.map fun t => mean env t.den) :
    Gives M (facts.filterMap fun v => unify (some e) ts v.items) e (.seq (h :: ts.map Ob.den)) (mark (variables ts) q) := by
  have says : ∀ env, Holds M (.seq (h :: ts.map Ob.den)) env ↔ M.P h (ts.map fun t => mean env t.den) := by
    intro env; rw [holds_fact M _ _ _ k, List.map_map]; rfl
  have zips : ∀ (vs : List Ob), vs.length = ts.length → (∀ x ∈ vs, x.den ≠ .nil) → ∀ env,
      (∀ p ∈ ts.zip vs, p.2.den ≠ .nil → mean env p.1.den = p.2.den) ↔ vs.map Ob.den = ts.map fun t => mean env t.den := by
    intro vs hl hn env
    clear says complete sound g
    induction ts generalizing vs with
    | nil => cases vs <;> simp_all
    | cons t ts ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        have := ih vs (by simpa using hl) (fun x h => hn x (.tail _ h))
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, this, List.map_cons, List.cons.injEq]
        have := hn v (.head _)
        simp [this, eq_comm]
  constructor
  · intro env
    rw [says]
    constructor
    · rintro ⟨e', he, a⟩
      obtain ⟨v, hv, u⟩ := List.mem_filterMap.1 he
      have s := unify_says ts v.items e g
      rw [u] at s
      obtain ⟨hl, hn, hp⟩ := sound v hv
      obtain ⟨a1, a2⟩ := (s.1 env).1 a
      exact ⟨a1, ((zips _ hl hn env).1 a2) ▸ hp⟩
    · rintro ⟨a, hp⟩
      obtain ⟨v, hv, ev⟩ := complete env a hp
      obtain ⟨hl, hn, -⟩ := sound v hv
      have s := unify_says ts v.items e g
      have z := (zips _ hl hn env).2 ev
      cases u : unify (some e) ts v.items with
      | none =>
        rw [u] at s
        obtain ⟨p, hp, n, ne⟩ := s env a
        exact absurd (z p hp n) ne
      | some e' =>
        rw [u] at s
        exact ⟨e', List.mem_filterMap.2 ⟨v, hv, u⟩, (s.1 env).2 ⟨a, z⟩⟩
  · intro e' he
    obtain ⟨v, hv, u⟩ := List.mem_filterMap.1 he
    have s := unify_says ts v.items e g
    rw [u] at s
    obtain ⟨hl, hn, -⟩ := sound v hv
    rw [alike_iff]
    intro i
    have gv : ∀ t ∈ variables ts, t.atomic = true → t.number ≠ 0 := by
      intro t ht
      exact ((goodTerm_iff t).1 (g t (List.mem_filter.1 (by simpa [variables] using mem_of_distinct ht)).1)).1
    rw [s.2, has_mark _ _ gv, mem_variables, ← alike_iff.1 al i]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨p, hp, -, k⟩
      exact ⟨p.1, (List.of_mem_zip hp).1, k⟩
    · rintro ⟨t, ht, k⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
      have hj' : j < v.items.length := by omega
      refine ⟨(ts[j], v.items[j]), ?_, hn _ (List.getElem_mem hj'), k⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩

end Ast
