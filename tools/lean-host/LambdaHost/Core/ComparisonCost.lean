import LambdaHost.Core.Delta
import LambdaHost.Core.Comparison
/-
WHAT THE CHECK OF A JOIN COSTS A WRITE, IN ROWS. A write is judged from the facts it adds: a test's join starts at each
of its said legs, over the added facts of that leg's fact type, and its other legs read what they share a variable with
(Core.Delta: fromLeg, deriveFrom). The rows it makes on the way are joinedFrom's, and each is one the test compares, so
their number bounds both what the check does and what it holds.

A leg's fan is the most facts an assignment that binds what the legs before it bind is joined with (Fans). A join makes
at most the added facts of its first leg times the fans of the others (joinedFrom_le). Where a uniqueness spans a role
the leg is joined on, its fan is one (unique_fan), and where that is so of every leg, each added fact is compared in one
row at most (onKeys_le): the check of `each Project's Start Date is before its End Date` reads one End Date for each
Start Date that changes, whatever the store holds.
-/
namespace Core.Join

/-- An assignment binds each of these variables. -/
def Binds (D : Nat → Prop) (e : Env) : Prop := ∀ i, D i → (e.lookup i).isSome = true

/-- What an assignment binds once a leg is joined in. -/
def after (D : Nat → Prop) (l : Leg) : Nat → Prop := fun i => D i ∨ (l.neg = false ∧ i ∈ vars l.args)

/-- Each leg in turn joins an assignment that binds what is bound before it with at most so many facts. -/
def Fans (P : List Fact) : (Nat → Prop) → List Leg → List Nat → Prop
  | _, [], [] => True
  | D, l :: ls, n :: ns => (∀ e, Binds D e → (step P [e] l).length ≤ n) ∧ Fans P (after D l) ls ns
  | _, _, _ => False

/-- The most rows legs with these fans make of one. -/
def product : List Nat → Nat
  | [] => 1
  | n :: ns => n * product ns

theorem step_each (P : List Fact) (l : Leg) : ∀ envs : List Env, step P envs l = envs.flatMap fun e => step P [e] l
  | [] => by unfold step; split <;> rfl
  | e :: es => by
    rw [List.flatMap_cons, ← step_each P l es]
    unfold step
    split
    · simp only [List.filter_cons, List.filter_nil]
      split <;> rfl
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem flatMap_length_le {α β : Type} {f : α → List β} {n : Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length ≤ n) → (xs.flatMap f).length ≤ xs.length * n
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := flatMap_length_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem step_binds {P : List Fact} {envs : List Env} {l : Leg} {D : Nat → Prop} (h : ∀ e ∈ envs, Binds D e) :
    ∀ e ∈ step P envs l, Binds (after D l) e := by
  intro e he i hi
  cases hn : l.neg with
  | true =>
    unfold step at he
    rw [if_pos hn] at he
    exact h e (List.mem_filter.mp he).1 i (hi.resolve_right fun hx => by rw [hn] at hx; cases hx.1)
  | false =>
    obtain ⟨e0, h0, v, -, hm⟩ := (mem_step_pos hn).mp he
    obtain ⟨hx, hv⟩ := matchArgs_sound hm
    rcases hi with hi | ⟨-, hi⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h e0 h0 i hi)
      simp [hx i w hw]
    · exact mapM_inst_isSome hv i hi

/-- Legs make of each assignment at most the product of their fans. -/
theorem joined_le {P : List Fact} : ∀ {ls : List Leg} {ns : List Nat} {D : Nat → Prop} {envs : List Env},
    Fans P D ls ns → (∀ e ∈ envs, Binds D e) → (ls.foldl (step P) envs).length ≤ envs.length * product ns
  | [], [], _, _, _, _ => by simp [product]
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | l :: ls, n :: ns, D, envs, h, hb => by
    have h1 : (step P envs l).length ≤ envs.length * n := by
      rw [step_each]
      exact flatMap_length_le fun e he => h.1 e (hb e he)
    have h2 := joined_le h.2 (step_binds (P := P) hb)
    rw [List.foldl_cons, product, ← Nat.mul_assoc]
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h1)

/-- The rows a join makes where its first leg reads the facts A and every other leg the population Q. -/
def joinedFrom (Q A : List Fact) (r : JRule) : List Env :=
  match r.legs with
  | [] => []
  | l :: ls => ls.foldl (step Q) (step A [[]] l)

/-- What the join derives is read off those rows, one after another. -/
theorem deriveFrom_joined (Q A : List Fact) (r : JRule) : deriveFrom Q A r = (joinedFrom Q A r).filterMap fun e =>
    if cmpsOk e r.cmps then (r.out.mapM (inst e)).map (r.head, ·) else none := by
  obtain ⟨head, out, legs, cmps⟩ := r
  cases legs <;> rfl

/-- From the facts a write adds, a join makes at most the product of its other legs' fans for each of those its first
leg reads. -/
theorem joinedFrom_le {Q A : List Fact} {r : JRule} {l : Leg} {ls : List Leg} {ns : List Nat} (hr : r.legs = l :: ls)
    (hl : l.neg = false) (hf : Fans Q (· ∈ vars l.args) ls ns) :
    (joinedFrom Q A r).length ≤ (ofType A l.ft).length * product ns := by
  have h1 : (step A [[]] l).length ≤ (ofType A l.ft).length := by
    simp only [step, hl, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split
    · split
      · rename_i h
        obtain ⟨v, hv, -⟩ := List.any_eq_true.mp h
        exact List.length_pos_of_mem hv
      · exact Nat.zero_le _
    · exact List.length_filterMap_le _ _
  have h2 : (joinedFrom Q A r).length ≤ (step A [[]] l).length * product ns := by
    unfold joinedFrom
    rw [hr]
    refine joined_le hf fun e he i hi => ?_
    exact step_binds (D := fun _ => False) (envs := [[]]) (fun _ _ _ h => h.elim) e he i (.inr ⟨hl, hi⟩)
  exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h1)

/-- A uniqueness spans the role j of a fact type: no two of its facts have one player there. -/
def Unique (P : List Fact) (k : String) (j : Nat) : Prop := (ofType P k).Pairwise fun v w => v[j]? ≠ w[j]?

theorem inst_of_match {e e' : Env} {args : List Arg} {v : List String} {j : Nat} {a : Arg}
    (h : matchArgs e args v = some e') (ha : args[j]? = some a) (hb : ∀ i ∈ vars [a], (e.lookup i).isSome = true) :
    v[j]? = inst e a := by
  obtain ⟨hx, hv⟩ := matchArgs_sound h
  have hj : v[j]? = (args[j]?).bind (inst e') := by
    clear h hx ha hb
    induction args generalizing v j with
    | nil => simp at hv; subst hv; simp
    | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hv
      obtain ⟨y, hy, ys, hys, rfl⟩ := hv
      cases j with
      | zero => simp [hy]
      | succ j => simpa using ih hys
  rw [hj, ha, Option.bind_some]
  cases a with
  | val c => rfl
  | var i =>
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb i (by simp [vars]))
    simp [inst, hw, hx i w hw]

/-- A denied leg keeps an assignment or drops it, and a said one is joined with one fact at most where a uniqueness
spans a role whose player the assignment knows. -/
theorem unique_fan {P : List Fact} {l : Leg} {D : Nat → Prop} (h : l.neg = true ∨ ∃ j a, l.args[j]? = some a ∧
    (∀ i ∈ vars [a], D i) ∧ Unique P l.ft j) : ∀ e, Binds D e → (step P [e] l).length ≤ 1 := by
  intro e hb
  cases hn : l.neg with
  | true =>
    simp only [step, hn, ↓reduceIte]
    exact List.length_filter_le _ _
  | false =>
    obtain ⟨j, a, ha, hD, hu⟩ := h.resolve_left (by simp [hn])
    simp only [step, hn, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split
    · split <;> simp
    · unfold Unique at hu
      have at_ : ∀ v e', matchArgs e l.args v = some e' → v[j]? = inst e a := fun v e' hm =>
        inst_of_match hm ha fun i hi => hb i (hD i hi)
      generalize ofType P l.ft = vs at hu
      induction vs with
      | nil => simp
      | cons v vs ih =>
        obtain ⟨hv, hvs⟩ := List.pairwise_cons.mp hu
        rw [List.filterMap_cons]
        split
        · exact ih hvs
        · rename_i e' hm
          have : vs.filterMap (matchArgs e l.args) = [] := List.filterMap_eq_nil_iff.mpr fun w hw => by
            cases hm' : matchArgs e l.args w with
            | none => rfl
            | some e'' => exact absurd ((at_ v e' hm).trans (at_ w e'' hm').symm) (hv w hw)
          simp [this]

/-- Each leg in turn is denied or is joined on a role a uniqueness spans, whose player is known before it. -/
def OnKeys (P : List Fact) : (Nat → Prop) → List Leg → Prop
  | _, [] => True
  | D, l :: ls => (l.neg = true ∨ ∃ j a, l.args[j]? = some a ∧ (∀ i ∈ vars [a], D i) ∧ Unique P l.ft j) ∧
      OnKeys P (after D l) ls

theorem onKeys_fans {P : List Fact} : ∀ {ls : List Leg} {D : Nat → Prop}, OnKeys P D ls →
    Fans P D ls (ls.map fun _ => 1)
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨unique_fan h.1, onKeys_fans h.2⟩

theorem product_ones {α : Type} : ∀ ls : List α, product (ls.map fun _ => 1) = 1
  | [] => rfl
  | _ :: ls => by simp [product, product_ones ls]

/-- Where each leg after the first is joined on a uniqueness, a join compares at most one row for each fact a write
adds of its first leg's fact type. -/
theorem onKeys_le {Q A : List Fact} {r : JRule} {l : Leg} {ls : List Leg} (hr : r.legs = l :: ls) (hl : l.neg = false)
    (hk : OnKeys Q (· ∈ vars l.args) ls) : (joinedFrom Q A r).length ≤ (ofType A l.ft).length := by
  have h := joinedFrom_le (A := A) hr hl (onKeys_fans hk)
  rwa [product_ones, Nat.mul_one] at h

/-- A comparison's check of a write: from each said leg of its path (fromLeg), the rows it compares are at most the
facts the write adds of that leg's fact type times what the other legs' roles reach from one of them, and one each where
each of those is joined on a uniqueness. -/
theorem comparison_rows (Q A : List Fact) (name : String) (p : List Leg × List Comp) (op : Op) (a b : Arg) (l : Leg)
    (hl : l ∈ saidOf (comparisonTest name p op a b)) :
    let r := fromLeg (comparisonTest name p op a b) l
    (∀ ns, Fans Q (· ∈ vars l.args) (r.legs.drop 1) ns →
      (joinedFrom Q A r).length ≤ (ofType A l.ft).length * product ns) ∧
    (OnKeys Q (· ∈ vars l.args) (r.legs.drop 1) → (joinedFrom Q A r).length ≤ (ofType A l.ft).length) := by
  have hn := saidOf_said l hl
  exact ⟨fun ns h => joinedFrom_le rfl hn h, fun h => onKeys_le rfl hn h⟩

end Core.Join
