import LambdaHost.Core.AskForms
import LambdaHost.Core.Families
import LambdaHost.Core.Aggregate
/-!
A QUESTION, AS A QUERY. A question in the words of the readings, `what Academic occupies some Room that is in Building
'69'?`, asks which things stand so to one another. What it says is a join of facts, as the body of a rule is, and what it
asks for is what a rule would conclude. So the reader reads it as such a rule, and the rule is written here as a query
(queryOf): each leg a fact type with what the leg says of its roles, the legs matched on what they share, a denied leg
taken away, and the values compared. A query's answer is then the facts that the rule derives, and no others (answers).
-/
namespace Core.Question
open Ask (Query Col Row)
open Join (Arg Leg JRule Comp)

def col (i : Nat) : Col := ⟨i, false⟩

/-- All of n columns. -/
def all (n : Nat) : List Col := (List.range n).map col

/-- The rows of n columns whose values at two of them are one. -/
def tie (n : Nat) (q : Query) (i j : Nat) : Query :=
  .joinon q q ((all n).map (fun c => (c, c)) ++ [(col i, col j)]) (some (all n))

/-- A query with what stands in its columns: a variable of the rule, or a value that every row has there. -/
structure Part where
  q : Query
  cols : List Arg

/-- The first column a variable or a value stands in. -/
def Part.place (p : Part) (a : Arg) : Option Nat := p.cols.findIdx? (· == a)

/-- The first column a variable stands in. -/
def Part.at (p : Part) (v : Nat) : Option Nat := p.place (.var v)

/-- The facts that have at a column what a leg says there: its value, or what an earlier column of the variable has. -/
def keep (args : List Arg) (q : Query) : Arg × Nat → Query
  | (.val c, i) => .sel q (col i) (.a c)
  | (.var v, i) => match args.findIdx? (· == .var v) with
    | some j => if j < i then tie args.length q j i else q
    | none => q

/-- A leg's fact type, of which only the facts are kept that say what the leg says: its values, and one value wherever
one variable stands. -/
def ofLeg (l : Leg) : Part := ⟨l.args.zipIdx.foldl (keep l.args) (.name l.ft), l.args⟩

/-- The columns two parts share, each variable of the second at the column the first has it in. -/
def shared (p s : Part) : List (Col × Col) := s.cols.zipIdx.filterMap fun (a, j) => match a with
  | .var v => (p.at v).map fun i => (col i, col j)
  | .val _ => none

/-- The columns of a second part that say a variable the first does not have. -/
def fresh (p s : Part) : List Nat := s.cols.zipIdx.filterMap fun (a, j) => match a with
  | .var v => if (p.at v).isNone && s.at v == some j then some j else none
  | .val _ => none

/-- Two parts matched on what they share: the first's columns, and those of the second that say more. -/
def both (p s : Part) : Part where
  q := .joinon p.q s.q (shared p s) (some (all p.cols.length ++ (fresh p s).map fun j => col (p.cols.length + j)))
  cols := p.cols ++ (fresh p s).filterMap (s.cols[·]?)

/-- The rows of a part that no row of another agrees with. -/
def without (p s : Part) : Part :=
  { p with q := .minus p.q (.joinon p.q s.q (shared p s) (some (all p.cols.length))) }

/-- A part that has a value in a column, one of its own where no column has it. -/
def Part.having (p : Part) : Arg → Part
  | .var _ => p
  | .val c => if p.cols.contains (.val c) then p else ⟨.pairwith p.q (.a c), p.cols ++ [.val c]⟩

/-- The rows of n columns whose values at two of them stand in a relation. A query compares by "less than" alone, and
of two values the one is less, or the other is, or neither. -/
def compared (n : Nat) (q : Query) (op : Join.Op) (i j : Nat) : Query :=
  let less := Query.cmp q (col i) (col j)
  let more := Query.cmp q (col j) (col i)
  match op with
  | .lt => less
  | .gt => more
  | .le => .minus q more
  | .ge => .minus q less
  | .eq => .minus (.minus q less) more
  | .ne => .minus q (.minus (.minus q less) more)
  | .same => tie n q i j
  | .other => .minus q (tie n q i j)
  | .typed | .untyped => q

/-- The rows of a part that a comparison holds of. A query has no form that asks a value's data type. -/
def Part.such (p : Part) (c : Comp) : Option Part := if c.op = .typed ∨ c.op = .untyped then none else do
  let p := (p.having c.a).having c.b
  return { p with q := compared p.cols.length p.q c.op (← p.place c.a) (← p.place c.b) }

/-- What the body of a rule says: its legs matched, its comparisons held, and its denied legs taken away. -/
def body (r : JRule) : Option Part := do
  let p :: ps := (saidOf r).map ofLeg | none
  let p ← r.cmps.foldlM Part.such (ps.foldl both p)
  return (negLegs r).foldl (fun p l => without p (ofLeg l)) p

/-- **The query of a rule**: what its body says, with the columns that it concludes. A rule that leaves a variable of its
consequent or of a comparison open, or denies a leg before it says one, has none. -/
def queryOf (r : JRule) : Option Query := do
  guard (Join.safeB { r with legs := saidOf r } && r.legs == saidOf r ++ negLegs r)
  let p := r.out.foldl Part.having (← body r)
  return .proj p.q ((← r.out.mapM p.place).map col)

/-! ### What each form answers -/

theorem rows_sel {t : String → Option (List Row)} {q : Query} {c : Col} {v : Obj} {out : List Row}
    (h : (Query.sel q c v).rows t = some out) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ c.val x = v := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rs, hr, h⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some h
  exact ⟨rs, hr, fun x => by simp⟩

theorem rows_minus {t : String → Option (List Row)} {l r : Query} {out : List Row}
    (h : (Query.minus l r).rows t = some out) :
    ∃ ls rs, l.rows t = some ls ∧ r.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ ls ∧ x ∉ rs := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hl, rs, hr, h⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some h
  exact ⟨ls, rs, hl, hr, fun x => by simp⟩

theorem rows_union {t : String → Option (List Row)} {l r : Query} {out : List Row}
    (h : (Query.union l r).rows t = some out) :
    ∃ ls rs, l.rows t = some ls ∧ r.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ ls ∨ x ∈ rs := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hl, rs, hr, h⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some h
  refine ⟨ls, rs, hl, hr, fun x => ?_⟩
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases hx : x ∈ ls <;> simp [hx]

theorem rows_joinon {t : String → Option (List Row)} {l r : Query} {on : List (Col × Col)} {cs : List Col}
    {out : List Row} (h : (Query.joinon l r on (some cs)).rows t = some out) :
    ∃ ls rs, l.rows t = some ls ∧ r.rows t = some rs ∧
      ∀ x, x ∈ out ↔ ∃ a ∈ ls, ∃ b ∈ rs, Ask.agree on a b = true ∧ x = Ask.pick cs (a ++ b) := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Ask.onto, Option.map_eq_some_iff] at h
  obtain ⟨ls, hl, rs, hr, m, hm, y, hy, rfl⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some hm
  obtain ⟨-, -, rfl⟩ := Ask.given_some hy
  refine ⟨ls, rs, hl, hr, fun x => ?_⟩
  simp only [mem_ddS, List.mem_map, Ask.matched, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨a, ha, b, ⟨hb, hg⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, hg, rfl⟩
  · rintro ⟨a, ha, b, hb, hg, rfl⟩
    exact ⟨_, ⟨a, ha, b, ⟨hb, hg⟩, rfl⟩, rfl⟩

/-! ### Rows and their columns -/

theorem val_append {a b : Row} {i : Nat} (h : i < a.length) : (col i).val (a ++ b) = (col i).val a := by
  simp [Col.val, Col.of, col, List.getElem?_append_left h]

theorem val_append_right {a b : Row} {i : Nat} : (col (a.length + i)).val (a ++ b) = (col i).val b := by
  simp [Col.val, Col.of, col, List.getElem?_append_right (Nat.le_add_right a.length i)]

theorem pick_all {a b : Row} : Ask.pick (all a.length) (a ++ b) = a := by
  apply List.ext_getElem
  · simp [Ask.pick, all]
  · intro i h1 h2
    simp only [Ask.pick, all, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    rw [val_append h2]
    simp [Col.val, Col.of, col, h2]

/-- Rows of one length that have the same value in every column are one. -/
theorem same_of {a b : Row} (hl : a.length = b.length) (h : ∀ i < a.length, (col i).val a = (col i).val b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [Col.val, Col.of, col, h1, h2] using this

/-- **A tie keeps the rows whose two values are one.** -/
theorem rows_tie {t : String → Option (List Row)} {n : Nat} {q : Query} {i j : Nat} {out : List Row}
    (h : (tie n q i j).rows t = some out) (wide : ∀ rs, q.rows t = some rs → ∀ r ∈ rs, r.length = n) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ (col i).val x = (col j).val x := by
  obtain ⟨ls, rs, hl, hr, hx⟩ := rows_joinon h
  obtain rfl : ls = rs := by rw [hl] at hr; exact Option.some.inj hr
  refine ⟨ls, hl, fun x => (hx x).trans ?_⟩
  constructor
  · rintro ⟨a, ha, b, hb, hg, rfl⟩
    have la := wide ls hl a ha
    have lb := wide ls hl b hb
    simp only [Ask.agree, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true, all,
      List.mem_range, Function.comp, decide_eq_true_eq, List.all_cons, List.all_nil,
      and_true] at hg
    obtain rfl : a = b := same_of (la.trans lb.symm) fun k hk => hg.1 k (la ▸ hk)
    rw [← la, pick_all]
    exact ⟨ha, hg.2⟩
  · rintro ⟨hx, he⟩
    refine ⟨x, hx, x, hx, ?_, ?_⟩
    · simp [Ask.agree, he]
    · rw [← wide ls hl x hx, pick_all]

/-! ### What a part means -/

/-- The rows of facts as a query reads them. -/
def store (P : List Fact) (k : String) : Option (List Row) := some ((ofType P k).map (·.map Obj.a))

/-- A row of columns under an assignment. -/
def rowOf (cols : List Arg) (σ : Nat → String) : Row := cols.map fun a => .a (Join.ev σ a)

/-- That a part's rows are what stands in its columns under the assignments that something holds of, which only what
stands in its columns decides. -/
structure Means (P : List Fact) (p : Part) (φ : (Nat → String) → Prop) : Prop where
  rows : ∀ out, p.q.rows (store P) = some out → ∀ x, x ∈ out ↔ ∃ σ, φ σ ∧ x = rowOf p.cols σ
  local_ : ∀ σ τ, (∀ v, Arg.var v ∈ p.cols → σ v = τ v) → φ σ → φ τ

theorem rowOf_congr {cols : List Arg} {σ τ : Nat → String} (h : ∀ v, Arg.var v ∈ cols → σ v = τ v) :
    rowOf cols σ = rowOf cols τ := by
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | var v => simp only [Join.ev, h v ha]
  | val c => rfl

theorem val_rowOf {cols : List Arg} {σ : Nat → String} {i : Nat} (h : i < cols.length) :
    (col i).val (rowOf cols σ) = .a (Join.ev σ cols[i]) := by
  simp [Col.val, Col.of, col, rowOf, h]

theorem place_some {p : Part} {a : Arg} {i : Nat} (h : p.place a = some i) :
    ∃ hi : i < p.cols.length, p.cols[i] = a := by
  obtain ⟨hi, he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hi, by simpa using he⟩

theorem at_some {p : Part} {v i : Nat} (h : p.at v = some i) : ∃ hi : i < p.cols.length, p.cols[i] = .var v :=
  place_some h

theorem at_mem {p : Part} {v : Nat} (h : Arg.var v ∈ p.cols) : ∃ i, p.at v = some i := by
  cases e : p.at v with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have := List.findIdx?_eq_none_iff.mp e _ h
    simp at this

/-- Rows of two parts agree on what these share exactly where the assignments do. -/
theorem agree_shared {p s : Part} {σ τ : Nat → String} :
    Ask.agree (shared p s) (rowOf p.cols σ) (rowOf s.cols τ) = true ↔
      ∀ v, Arg.var v ∈ p.cols → Arg.var v ∈ s.cols → σ v = τ v := by
  simp only [Ask.agree, List.all_eq_true, decide_eq_true_eq, shared, List.mem_filterMap]
  constructor
  · intro h v hp hs
    obtain ⟨i, hi⟩ := at_mem hp
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hs
    obtain ⟨hi', hv⟩ := at_some hi
    have := h (col i, col j) ⟨(.var v, j), by rw [List.mem_zipIdx_iff_getElem?]; simp [hj, he], by simp [hi]⟩
    rw [val_rowOf hi', val_rowOf hj, hv, he] at this
    simpa [Join.ev] using this
  · rintro h ⟨a, b⟩ ⟨⟨x, j⟩, hx, he⟩
    cases x with
    | val c => cases he
    | var v =>
      obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp he
      cases he
      rw [List.mem_zipIdx_iff_getElem?] at hx
      obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨hi', hv⟩ := at_some hi
      simp only [] at hx
      rw [val_rowOf hi', val_rowOf hj, hv, hx]
      simp only [Join.ev]
      rw [h v (hv ▸ List.getElem_mem hi') (hx ▸ List.getElem_mem hj)]

/-- **Matched, two parts mean what both do.** -/
theorem both_means {P : List Fact} {p s : Part} {φ ψ : (Nat → String) → Prop} (hp : Means P p φ) (hs : Means P s ψ) :
    Means P (both p s) fun σ => φ σ ∧ ψ σ where
  rows := by
    intro out h x
    obtain ⟨ls, rs, hl, hr, hx⟩ := rows_joinon h
    rw [hx]
    have picked : ∀ σ τ, Ask.pick (all p.cols.length ++ (fresh p s).map fun j => col (p.cols.length + j))
        (rowOf p.cols σ ++ rowOf s.cols τ) =
          rowOf p.cols σ ++ rowOf ((fresh p s).filterMap (s.cols[·]?)) τ := by
      intro σ τ
      have ln : (rowOf p.cols σ).length = p.cols.length := by simp [rowOf]
      have first := pick_all (a := rowOf p.cols σ) (b := rowOf s.cols τ)
      rw [ln] at first
      simp only [Ask.pick, List.map_append] at first ⊢
      rw [first]
      congr 1
      rw [List.map_map]
      have inside : ∀ j ∈ fresh p s, j < s.cols.length := by
        intro j hj
        obtain ⟨⟨a, i⟩, hm, he⟩ := List.mem_filterMap.mp hj
        rw [List.mem_zipIdx_iff_getElem?] at hm
        have hi := (List.getElem?_eq_some_iff.mp hm).1
        cases a with
        | val c => cases he
        | var v => simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he; exact he.2 ▸ hi
      generalize fresh p s = js at inside
      induction js with
      | nil => rfl
      | cons j js ih =>
        have hj := inside j (List.mem_cons_self ..)
        rw [List.map_cons, ih fun k hk => inside k (List.mem_cons_of_mem _ hk)]
        have e : s.cols[j]? = some s.cols[j] := List.getElem?_eq_getElem hj
        rw [List.filterMap_cons, e]
        simp only [rowOf, List.map_cons, Function.comp]
        congr 1
        have := val_append_right (a := rowOf p.cols σ) (b := rowOf s.cols τ) (i := j)
        rw [ln] at this
        exact this.trans (val_rowOf hj)
    constructor
    · rintro ⟨a, ha, b, hb, hg, rfl⟩
      obtain ⟨σ, hσ, rfl⟩ := (hp.rows _ hl a).mp ha
      obtain ⟨τ, hτ, rfl⟩ := (hs.rows _ hr b).mp hb
      have he := agree_shared.mp hg
      classical
      let ρ : Nat → String := fun v => if Arg.var v ∈ p.cols then σ v else τ v
      have hρσ : ∀ v, Arg.var v ∈ p.cols → σ v = ρ v := fun v hv => by simp [ρ, hv]
      have hρτ : ∀ v, Arg.var v ∈ s.cols → τ v = ρ v := fun v hv => by
        by_cases hm : Arg.var v ∈ p.cols
        · simp [ρ, hm, he v hm hv]
        · simp [ρ, hm]
      refine ⟨ρ, ⟨hp.local_ σ ρ hρσ hσ, hs.local_ τ ρ hρτ hτ⟩, ?_⟩
      rw [picked, rowOf_congr hρσ]
      have sub : ∀ v, Arg.var v ∈ (fresh p s).filterMap (s.cols[·]?) → τ v = ρ v := fun v hv => by
        obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hv
        exact hρτ v (List.mem_of_getElem? hj)
      rw [rowOf_congr sub]
      simp [both, rowOf]
    · rintro ⟨σ, ⟨hφ, hψ⟩, rfl⟩
      refine ⟨_, (hp.rows _ hl _).mpr ⟨σ, hφ, rfl⟩, _, (hs.rows _ hr _).mpr ⟨σ, hψ, rfl⟩,
        agree_shared.mpr fun _ _ _ => rfl, ?_⟩
      rw [picked]
      simp [both, rowOf]
  local_ := by
    intro σ τ h ⟨hφ, hψ⟩
    have first : ∀ v, Arg.var v ∈ p.cols → σ v = τ v := fun v hv => h v (List.mem_append_left _ hv)
    refine ⟨hp.local_ σ τ first hφ, hs.local_ σ τ (fun v hv => ?_) hψ⟩
    by_cases hm : Arg.var v ∈ p.cols
    · exact first v hm
    · obtain ⟨j, hj⟩ := at_mem hv
      obtain ⟨hj', he⟩ := at_some hj
      have none_ : p.at v = none := by
        cases e : p.at v with
        | none => rfl
        | some i => obtain ⟨hi, hv'⟩ := at_some e; exact absurd (hv' ▸ List.getElem_mem hi) hm
      refine h v (List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_filterMap.mpr
        ⟨(.var v, j), by rw [List.mem_zipIdx_iff_getElem?]; simp [hj', he], by simp [none_, hj]⟩, ?_⟩))
      rw [List.getElem?_eq_getElem hj', he]

/-- **A denied part leaves what none of its rows agrees with.** -/
theorem without_means {P : List Fact} {p s : Part} {φ ψ : (Nat → String) → Prop} (hp : Means P p φ) (hs : Means P s ψ) :
    Means P (without p s) fun σ => φ σ ∧ ∀ τ, (∀ v, Arg.var v ∈ p.cols → τ v = σ v) → ¬ ψ τ where
  rows := by
    intro out h x
    obtain ⟨ls, rs, hl, hr, hx⟩ := rows_minus h
    obtain ⟨as, bs, ha, hb, hy⟩ := rows_joinon hr
    obtain rfl : ls = as := by rw [hl] at ha; exact Option.some.inj ha
    rw [hx, hp.rows _ hl]
    constructor
    · rintro ⟨⟨σ, hφ, rfl⟩, hn⟩
      refine ⟨σ, ⟨hφ, fun τ ht hψ => hn ((hy _).mpr ⟨_, (hp.rows _ hl _).mpr ⟨σ, hφ, rfl⟩, _,
        (hs.rows _ hb _).mpr ⟨τ, hψ, rfl⟩, agree_shared.mpr fun v hv _ => (ht v hv).symm, ?_⟩)⟩, rfl⟩
      have := pick_all (a := rowOf p.cols σ) (b := rowOf s.cols τ)
      rw [show (rowOf p.cols σ).length = p.cols.length by simp [rowOf]] at this
      exact this.symm
    · rintro ⟨σ, ⟨hφ, hn⟩, rfl⟩
      refine ⟨⟨σ, hφ, rfl⟩, fun hm => ?_⟩
      obtain ⟨a, ha', b, hb', hg, he⟩ := (hy _).mp hm
      obtain ⟨σ', hφ', rfl⟩ := (hp.rows _ hl a).mp ha'
      obtain ⟨τ, hψ, rfl⟩ := (hs.rows _ hb b).mp hb'
      have := pick_all (a := rowOf p.cols σ') (b := rowOf s.cols τ)
      rw [show (rowOf p.cols σ').length = p.cols.length by simp [rowOf]] at this
      rw [this] at he
      have same : ∀ v, Arg.var v ∈ p.cols → σ v = σ' v := by
        intro v hv
        obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hv
        have := congrArg (Col.val (col i)) he
        rw [show rowOf (without p s).cols σ = rowOf p.cols σ from rfl, val_rowOf hi, val_rowOf hi, hv] at this
        simpa [Join.ev] using this
      classical
      refine hn (fun v => if Arg.var v ∈ p.cols then σ v else τ v) (fun v hv => by simp [hv])
        (hs.local_ τ _ (fun v hv => ?_) hψ)
      by_cases hm : Arg.var v ∈ p.cols
      · simp [hm, same v hm, agree_shared.mp hg v hm hv]
      · simp [hm]
  local_ := by
    intro σ τ h ⟨hφ, hn⟩
    exact ⟨hp.local_ σ τ h hφ, fun ρ hρ => hn ρ fun v hv => (hρ v hv).trans (h v hv).symm⟩

/-! ### A leg -/

theorem rows_pairwith {t : String → Option (List Row)} {q : Query} {v : Obj} {out : List Row}
    (h : (Query.pairwith q v).rows t = some out) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ ∃ r ∈ rs, x = r ++ [v] := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨rs, hr, y, hy, rfl⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some hy
  exact ⟨rs, hr, fun x => by simp [mem_ddS, eq_comm]⟩

theorem rows_proj {t : String → Option (List Row)} {q : Query} {cs : List Col} {out : List Row}
    (h : (Query.proj q cs).rows t = some out) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ ∃ r ∈ rs, x = Ask.pick cs r := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Ask.onto, Option.map_eq_some_iff] at h
  obtain ⟨rs, hr, y, hy, rfl⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some hy
  exact ⟨rs, hr, fun x => by simp [mem_ddS, eq_comm]⟩

theorem rows_cmp {t : String → Option (List Row)} {q : Query} {i j : Col} {out : List Row}
    (h : (Query.cmp q i j).rows t = some out) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ Join.holds .lt (i.str x) (j.str x) = true := by
  simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rs, hr, h⟩ := h
  obtain ⟨-, -, rfl⟩ := Ask.given_some h
  exact ⟨rs, hr, fun x => by simp⟩

/-- What a row has at a column, as a leg says it. -/
def Met (args : List Arg) (x : Row) : Arg × Nat → Prop
  | (.val c, i) => (col i).val x = .a c
  | (.var v, i) => ∀ j, args.findIdx? (· == .var v) = some j → j < i → (col j).val x = (col i).val x

theorem rows_keep {t : String → Option (List Row)} {args : List Arg} {q : Query} {a : Arg × Nat} {out : List Row}
    (h : (keep args q a).rows t = some out) (wide : ∀ rs, q.rows t = some rs → ∀ r ∈ rs, r.length = args.length) :
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ Met args x a := by
  obtain ⟨a, i⟩ := a
  cases a with
  | val c => exact rows_sel h
  | var v =>
    simp only [keep] at h
    split at h
    · rename_i j hj
      split at h
      · rename_i hlt
        obtain ⟨rs, hr, hx⟩ := rows_tie h wide
        refine ⟨rs, hr, fun x => (hx x).trans (and_congr_right fun _ => ?_)⟩
        exact ⟨fun he k hk _ => by rw [hj] at hk; cases hk; exact he, fun hm => hm j hj hlt⟩
      · rename_i hn
        exact ⟨out, h, fun x => ⟨fun hx => ⟨hx, fun k hk hlt => by rw [hj] at hk; cases hk; exact absurd hlt hn⟩,
          And.left⟩⟩
    · rename_i hn
      exact ⟨out, h, fun x => ⟨fun hx => ⟨hx, fun k hk _ => by rw [hn] at hk; cases hk⟩, And.left⟩⟩

theorem rows_kept {t : String → Option (List Row)} {args : List Arg} : ∀ {xs : List (Arg × Nat)} {q : Query}
    {out : List Row}, (xs.foldl (keep args) q).rows t = some out →
    (∀ rs, q.rows t = some rs → ∀ r ∈ rs, r.length = args.length) →
    ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ ∀ a ∈ xs, Met args x a
  | [], q, out, h, _ => ⟨out, h, fun x => by simp⟩
  | a :: xs, q, out, h, wide => by
    have next : ∀ rs, (keep args q a).rows t = some rs → ∀ r ∈ rs, r.length = args.length := fun rs hr r hm => by
      obtain ⟨rs', hr', hx⟩ := rows_keep hr wide
      exact wide rs' hr' r ((hx r).mp hm).1
    obtain ⟨rs, hr, hx⟩ := rows_kept (xs := xs) h next
    obtain ⟨rs', hr', hy⟩ := rows_keep hr wide
    refine ⟨rs', hr', fun x => ?_⟩
    rw [hx, hy, List.forall_mem_cons, and_assoc]

/-- What a leg says is a fact. -/
def Said (P : List Fact) (l : Leg) (σ : Nat → String) : Prop := (l.ft, l.args.map (Join.ev σ)) ∈ P

/-- **The rows of a leg are the facts it says.** -/
theorem leg_means {P : List Fact} {l : Leg} (wide : ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) :
    Means P (ofLeg l) (Said P l) where
  rows := by
    intro out h x
    obtain ⟨rs, hr, hx⟩ := rows_kept h (by
      intro rs hr r hm
      cases hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      simpa using wide v (mem_ofType.mp hv))
    cases hr
    rw [hx, List.mem_map]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hm⟩
      have hv := mem_ofType.mp hv
      have ln := wide v hv
      have at_ : ∀ i (hi : i < v.length), (col i).val (v.map Obj.a) = .a v[i] := fun i hi => by
        simp [Col.val, Col.of, col, hi]
      let σ : Nat → String := fun u => ((l.args.findIdx? (· == .var u)).bind (v[·]?)).getD ""
      have e : l.args.map (Join.ev σ) = v := by
        apply List.ext_getElem (by simp [ln])
        intro i h1 h2
        have hi : i < l.args.length := by simpa using h1
        rw [List.getElem_map]
        have met := hm (l.args[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hi])
        cases ha : l.args[i] with
        | val c =>
          rw [ha] at met
          have := (at_ i h2).symm.trans met
          simpa [Join.ev, eq_comm] using this
        | var u =>
          rw [ha] at met
          have some_ : (l.args.findIdx? (· == .var u)).isSome := by
            rw [List.findIdx?_isSome, List.any_eq_true]
            exact ⟨_, List.getElem_mem hi, by simp [ha]⟩
          obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp some_
          obtain ⟨hj', -, before⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
          have hjv : j < v.length := ln ▸ hj'
          have value : Join.ev σ (.var u) = v[j] := by simp [Join.ev, σ, hj, hjv]
          rw [value]
          rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
          · have := met j hj hlt
            rw [at_ j hjv, at_ i h2] at this
            simpa using this
          · rfl
          · exact absurd (by simp [ha] : (l.args[i] == Arg.var u) = true) (by simpa using before i hgt)
      refine ⟨σ, by rw [Said, e]; exact hv, ?_⟩
      rw [← e]
      simp [rowOf, ofLeg]
    · rintro ⟨σ, hs, rfl⟩
      refine ⟨⟨l.args.map (Join.ev σ), mem_ofType.mpr hs, by simp [rowOf, ofLeg]⟩, ?_⟩
      rintro ⟨a, i⟩ ha
      rw [List.mem_zipIdx_iff_getElem?] at ha
      obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [] at hi ha
      show Met l.args (rowOf l.args σ) (a, i)
      cases a with
      | val c =>
        show (col i).val _ = _
        rw [val_rowOf hi, ha]
        rfl
      | var u =>
        intro j hj _
        obtain ⟨hj', he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
        rw [val_rowOf hj', val_rowOf hi, ha, show l.args[j] = .var u by simpa using he]
  local_ := by
    intro σ τ h hs
    have e : l.args.map (Join.ev σ) = l.args.map (Join.ev τ) := List.map_congr_left fun a ha => by
      cases a with
      | var v => exact h v ha
      | val c => rfl
    rw [Said, ← e]
    exact hs

/-! ### Values and comparisons -/

theorem having_vars {p : Part} {a : Arg} {v : Nat} : .var v ∈ (p.having a).cols ↔ .var v ∈ p.cols := by
  cases a with
  | var u => rfl
  | val c => simp only [Part.having]; split <;> simp

/-- A part that has a value in a column means what it meant. -/
theorem having_means {P : List Fact} {p : Part} {φ : (Nat → String) → Prop} (hp : Means P p φ) (a : Arg) :
    Means P (p.having a) φ where
  rows := by
    cases a with
    | var u => exact hp.rows
    | val c =>
      simp only [Part.having]
      split
      · exact hp.rows
      · intro out h x
        obtain ⟨rs, hr, hx⟩ := rows_pairwith h
        rw [hx]
        constructor
        · rintro ⟨r, hm, rfl⟩
          obtain ⟨σ, hs, rfl⟩ := (hp.rows _ hr r).mp hm
          exact ⟨σ, hs, by simp [rowOf, Join.ev]⟩
        · rintro ⟨σ, hs, rfl⟩
          exact ⟨_, (hp.rows _ hr _).mpr ⟨σ, hs, rfl⟩, by simp [rowOf, Join.ev]⟩
  local_ := fun σ τ h => hp.local_ σ τ fun v hv => h v (having_vars.mpr hv)

theorem str_rowOf {cols : List Arg} {σ : Nat → String} {i : Nat} (h : i < cols.length) :
    (col i).str (rowOf cols σ) = Join.ev σ cols[i] := by
  simp [Col.str, Col.of, col, rowOf, h]

theorem compareVal_swap (x y : String) : Join.compareVal y x = (Join.compareVal x y).swap := by
  unfold Join.compareVal
  rcases Join.decimal? x with _ | ⟨m, a⟩ <;> rcases Join.decimal? y with _ | ⟨n, b⟩ <;>
    first
      | exact Std.OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering))
      | exact Std.OrientedCmp.eq_swap (cmp := (compare : Int → Int → Ordering))

/-- That a query answers those rows of another of which a test holds. -/
def Keeps (t : String → Option (List Row)) (q' q : Query) (test : Row → Prop) : Prop :=
  ∀ out, q'.rows t = some out → ∃ rs, q.rows t = some rs ∧ ∀ x, x ∈ out ↔ x ∈ rs ∧ test x

theorem keeps_self {t : String → Option (List Row)} {q : Query} : Keeps t q q fun _ => True :=
  fun out h => ⟨out, h, fun x => by simp⟩

theorem keeps_cmp {t : String → Option (List Row)} {q : Query} (i j : Col) :
    Keeps t (.cmp q i j) q fun x => Join.holds .lt (i.str x) (j.str x) = true := fun _ h => rows_cmp h

theorem keeps_minus {t : String → Option (List Row)} {l r q : Query} {T₁ T₂ : Row → Prop} (hl : Keeps t l q T₁)
    (hr : Keeps t r q T₂) : Keeps t (.minus l r) q fun x => T₁ x ∧ ¬ T₂ x := by
  intro out h
  obtain ⟨ls, rs, h1, h2, hx⟩ := rows_minus h
  obtain ⟨qs, h3, hy⟩ := hl ls h1
  obtain ⟨qs', h4, hz⟩ := hr rs h2
  obtain rfl : qs = qs' := by rw [h3] at h4; exact Option.some.inj h4
  refine ⟨qs, h3, fun x => ?_⟩
  rw [hx, hy, hz]
  constructor
  · rintro ⟨⟨hm, h1⟩, hn⟩
    exact ⟨hm, h1, fun h2 => hn ⟨hm, h2⟩⟩
  · rintro ⟨hm, h1, h2⟩
    exact ⟨⟨hm, h1⟩, fun h => h2 h.2⟩

/-- What a comparison of two columns asks of a row. -/
def Asks (op : Join.Op) (i j : Nat) (x : Row) : Prop :=
  let less := Join.holds .lt ((col i).str x) ((col j).str x) = true
  let more := Join.holds .lt ((col j).str x) ((col i).str x) = true
  match op with
  | .lt => less
  | .gt => more
  | .le => ¬ more
  | .ge => ¬ less
  | .eq => ¬ less ∧ ¬ more
  | .ne => less ∨ more
  | .same => (col i).val x = (col j).val x
  | .other => (col i).val x ≠ (col j).val x
  | .typed | .untyped => True

theorem keeps_compared {t : String → Option (List Row)} {n : Nat} {q : Query} (op : Join.Op) (i j : Nat)
    (wide : ∀ rs, q.rows t = some rs → ∀ r ∈ rs, r.length = n) :
    Keeps t (compared n q op i j) q (Asks op i j) := by
  have less := keeps_cmp (t := t) (q := q) (col i) (col j)
  have more := keeps_cmp (t := t) (q := q) (col j) (col i)
  have tied : Keeps t (tie n q i j) q fun x => (col i).val x = (col j).val x := fun _ h => rows_tie h wide
  have to_ : ∀ {q' : Query} {T T' : Row → Prop}, Keeps t q' q T → (∀ x, T x ↔ T' x) → Keeps t q' q T' :=
    fun h e out ho => let ⟨rs, hr, hx⟩ := h out ho; ⟨rs, hr, fun x => (hx x).trans (and_congr_right fun _ => e x)⟩
  cases op with
  | lt => exact less
  | gt => exact more
  | le => exact to_ (keeps_minus keeps_self more) fun x => by simp [Asks]
  | ge => exact to_ (keeps_minus keeps_self less) fun x => by simp [Asks]
  | eq => exact to_ (keeps_minus (keeps_minus keeps_self less) more) fun x => by simp [Asks]
  | ne =>
    refine to_ (keeps_minus keeps_self (keeps_minus (keeps_minus keeps_self less) more)) fun x => ?_
    simp only [Asks, true_and]
    generalize (Join.holds .lt ((col i).str x) ((col j).str x)) = a
    generalize (Join.holds .lt ((col j).str x) ((col i).str x)) = b
    cases a <;> cases b <;> simp
  | same => exact tied
  | other => exact to_ (keeps_minus keeps_self tied) fun x => by simp [Asks]
  | typed | untyped => exact keeps_self

theorem asks_rowOf {cols : List Arg} {σ : Nat → String} (op : Join.Op) (hop : ¬ (op = .typed ∨ op = .untyped)) {i j : Nat}
    (hi : i < cols.length) (hj : j < cols.length) : Asks op i j (rowOf cols σ) ↔ Join.holds op (Join.ev σ cols[i]) (Join.ev σ cols[j]) = true := by
  unfold Asks
  simp only [str_rowOf hi, str_rowOf hj, val_rowOf hi, val_rowOf hj]
  generalize Join.ev σ cols[i] = x
  generalize Join.ev σ cols[j] = y
  have swap := compareVal_swap x y
  cases op
  case typed => exact absurd (.inl rfl) hop
  case untyped => exact absurd (.inr rfl) hop
  all_goals simp only [Join.holds, swap] <;> cases Join.compareVal x y <;> simp

/-- **What a comparison keeps**: the rows whose two values stand so. -/
theorem compared_means {P : List Fact} {p : Part} {φ : (Nat → String) → Prop} (hp : Means P p φ) (op : Join.Op)
    (hop : ¬ (op = .typed ∨ op = .untyped))
    {i j : Nat} (hi : i < p.cols.length) (hj : j < p.cols.length) :
    Means P { p with q := compared p.cols.length p.q op i j }
      fun σ => φ σ ∧ Join.holds op (Join.ev σ p.cols[i]) (Join.ev σ p.cols[j]) = true where
  rows := by
    intro out h x
    obtain ⟨rs, hr, hx⟩ := keeps_compared op i j (fun rs hr r hm => by
      obtain ⟨σ, -, rfl⟩ := (hp.rows _ hr r).mp hm
      simp [rowOf]) out h
    rw [hx, hp.rows _ hr]
    constructor
    · rintro ⟨⟨σ, hs, rfl⟩, ht⟩
      exact ⟨σ, ⟨hs, (asks_rowOf op hop hi hj).mp ht⟩, rfl⟩
    · rintro ⟨σ, ⟨hs, ht⟩, rfl⟩
      exact ⟨⟨σ, hs, rfl⟩, (asks_rowOf op hop hi hj).mpr ht⟩
  local_ := by
    intro σ τ h ⟨hs, ht⟩
    have same : ∀ k (hk : k < p.cols.length), Join.ev σ p.cols[k] = Join.ev τ p.cols[k] := by
      intro k hk
      cases ha : p.cols[k] with
      | var v => exact h v (ha ▸ List.getElem_mem hk)
      | val c => rfl
    refine ⟨hp.local_ σ τ h hs, ?_⟩
    rw [← same i hi, ← same j hj]
    exact ht

/-! ### A rule -/

/-- The variables of some legs. -/
def Of (ls : List Leg) (v : Nat) : Prop := ∃ l ∈ ls, v ∈ Join.vars l.args

theorem mem_vars {as : List Arg} {v : Nat} : v ∈ Join.vars as ↔ .var v ∈ as := by
  induction as with
  | nil => simp [Join.vars]
  | cons a as ih => cases a <;> simp_all [Join.vars]

theorem both_vars {p s : Part} {v : Nat} : .var v ∈ (both p s).cols ↔ .var v ∈ p.cols ∨ .var v ∈ s.cols := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp h
      exact .inr (List.mem_of_getElem? hj)
  · intro h
    by_cases hm : Arg.var v ∈ p.cols
    · exact List.mem_append_left _ hm
    have hv := h.resolve_left hm
    obtain ⟨j, hj⟩ := at_mem hv
    obtain ⟨hj', he⟩ := at_some hj
    have none_ : p.at v = none := by
      cases e : p.at v with
      | none => rfl
      | some i => obtain ⟨hi, hv'⟩ := at_some e; exact absurd (hv' ▸ List.getElem_mem hi) hm
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_filterMap.mpr
      ⟨(.var v, j), by rw [List.mem_zipIdx_iff_getElem?]; simp [hj', he], by simp [none_, hj]⟩,
      by rw [List.getElem?_eq_getElem hj', he]⟩)

theorem legs_means {P : List Fact} : ∀ (ls : List Leg) {p : Part} {φ : (Nat → String) → Prop},
    (∀ l ∈ ls, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) → Means P p φ →
    Means P ((ls.map ofLeg).foldl both p) (fun σ => φ σ ∧ ∀ l ∈ ls, Said P l σ) ∧
      ∀ v, .var v ∈ ((ls.map ofLeg).foldl both p).cols ↔ .var v ∈ p.cols ∨ Of ls v
  | [], p, φ, _, hp => ⟨by simpa using hp, fun v => by simp [Of]⟩
  | l :: ls, p, φ, wide, hp => by
    obtain ⟨h, hv⟩ := legs_means ls (fun l' hl => wide l' (List.mem_cons_of_mem _ hl))
      (both_means hp (leg_means (wide l (List.mem_cons_self ..))))
    refine ⟨?_, fun v => ?_⟩
    · have e : (fun σ => (φ σ ∧ Said P l σ) ∧ ∀ l ∈ ls, Said P l σ) = fun σ => φ σ ∧ ∀ l' ∈ l :: ls, Said P l' σ := by
        funext σ; simp [and_assoc]
      exact e ▸ h
    · refine (hv v).trans ?_
      rw [both_vars]
      simp [Of, ofLeg, mem_vars, or_assoc]

theorem such_means {P : List Fact} {p p' : Part} {φ : (Nat → String) → Prop} {c : Comp} (hp : Means P p φ)
    (h : p.such c = some p') : Means P p' (fun σ => φ σ ∧ Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      ∀ v, .var v ∈ p'.cols ↔ .var v ∈ p.cols := by
  unfold Part.such at h
  split at h
  · cases h
  rename_i hop
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  obtain ⟨hi, ea⟩ := place_some hi
  obtain ⟨hj, eb⟩ := place_some hj
  refine ⟨?_, fun v => having_vars.trans having_vars⟩
  have := compared_means (having_means (having_means hp c.a) c.b) c.op hop hi hj
  rwa [ea, eb] at this

theorem cmps_means {P : List Fact} : ∀ (cs : List Comp) {p p' : Part} {φ : (Nat → String) → Prop}, Means P p φ →
    cs.foldlM Part.such p = some p' →
    Means P p' (fun σ => φ σ ∧ ∀ c ∈ cs, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      ∀ v, .var v ∈ p'.cols ↔ .var v ∈ p.cols
  | [], p, p', φ, hp, h => by cases h; exact ⟨by simpa using hp, fun _ => Iff.rfl⟩
  | c :: cs, p, p', φ, hp, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p1, h1, h⟩ := h
    obtain ⟨hm, hv⟩ := such_means hp h1
    obtain ⟨hm', hv'⟩ := cmps_means cs hm h
    refine ⟨?_, fun v => (hv' v).trans (hv v)⟩
    have e : (fun σ => (φ σ ∧ Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
        ∀ c ∈ cs, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) =
          fun σ => φ σ ∧ ∀ c' ∈ c :: cs, Join.holds c'.op (Join.ev σ c'.a) (Join.ev σ c'.b) = true := by
      funext σ; simp [and_assoc]
    exact e ▸ hm'

theorem denied_means {P : List Fact} : ∀ (ls : List Leg) {p : Part} {φ : (Nat → String) → Prop},
    (∀ l ∈ ls, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) → Means P p φ →
    Means P (ls.foldl (fun p l => without p (ofLeg l)) p) (fun σ => φ σ ∧ ∀ l ∈ ls, ∀ τ : Nat → String,
      (∀ v, .var v ∈ p.cols → τ v = σ v) → ¬ Said P l τ) ∧
      (ls.foldl (fun p l => without p (ofLeg l)) p).cols = p.cols
  | [], p, φ, _, hp => ⟨by simpa using hp, rfl⟩
  | l :: ls, p, φ, wide, hp => by
    obtain ⟨h, hv⟩ := denied_means ls (fun l' hl => wide l' (List.mem_cons_of_mem _ hl))
      (without_means hp (leg_means (wide l (List.mem_cons_self ..))))
    refine ⟨?_, hv⟩
    have e : (fun σ => (φ σ ∧ ∀ τ, (∀ v, Arg.var v ∈ p.cols → τ v = σ v) → ¬ Said P l τ) ∧ ∀ l ∈ ls,
        ∀ τ : Nat → String, (∀ v, Arg.var v ∈ (without p (ofLeg l)).cols → τ v = σ v) → ¬ Said P l τ) =
          fun σ => φ σ ∧ ∀ l' ∈ l :: ls, ∀ τ : Nat → String, (∀ v, .var v ∈ p.cols → τ v = σ v) → ¬ Said P l' τ := by
      funext σ
      simp only [List.forall_mem_cons, and_assoc]
      rfl
    exact e ▸ h

/-- **A question is answered with the facts that its rule derives, and no others**, where each fact has a value for every
role of the legs that say its fact type. -/
theorem answers {P : List Fact} {r : JRule} {q : Query} {out : List Row} (h : queryOf r = some q)
    (wide : ∀ l ∈ r.legs, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) (hr : q.rows (store P) = some out) (x : Row) :
    x ∈ out ↔ ∃ f ∈ Join.derive P r, x = f.2.map Obj.a := by
  unfold queryOf at h
  cases ok : Join.safeB { r with legs := saidOf r } && r.legs == saidOf r ++ negLegs r with
  | false => rw [ok] at h; cases h
  | true =>
  rw [ok] at h
  simp only [guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    exists_const, true_and] at h
  obtain ⟨p, hb, is, hi, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨safe, split_⟩ := ok
  have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨split_, saidOf_said, negLegs_denied, (Join.safeB_iff _).mp safe⟩
  have wideS : ∀ l ∈ saidOf r, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length := fun l hl =>
    wide l (split_ ▸ List.mem_append_left _ hl)
  have wideN : ∀ l ∈ negLegs r, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length := fun l hl =>
    wide l (split_ ▸ List.mem_append_right _ hl)
  -- what the body means
  have means : Means P p (fun σ => ((∀ l ∈ saidOf r, Said P l σ) ∧
      ∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧ ∀ l ∈ negLegs r, ∀ τ : Nat → String,
        (∀ v, Of (saidOf r) v → τ v = σ v) → ¬ Said P l τ) := by
    unfold body at hb
    cases hs : saidOf r with
    | nil => rw [hs] at hb; cases hb
    | cons l ls =>
      rw [hs] at hb wideS
      simp only [List.map_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
      obtain ⟨p1, hc, rfl⟩ := hb
      obtain ⟨m1, v1⟩ := legs_means ls (fun l' hl => wideS l' (List.mem_cons_of_mem _ hl))
        (leg_means (wideS l (List.mem_cons_self ..)))
      obtain ⟨m2, v2⟩ := cmps_means r.cmps m1 hc
      have m3 := (denied_means (negLegs r) wideN m2).1
      have vars_ : ∀ v, .var v ∈ p1.cols ↔ Of (l :: ls) v := fun v => by
        rw [v2, v1]
        simp [Of, ofLeg, mem_vars]
      simp only [vars_] at m3
      simpa only [List.forall_mem_cons] using m3
  -- and what it concludes
  have held : ∀ (as : List Arg) (p : Part) (φ : (Nat → String) → Prop), Means P p φ →
      Means P (as.foldl Part.having p) φ := by
    intro as
    induction as with
    | nil => exact fun _ _ h => h
    | cons a as ih => exact fun p φ h => ih _ _ (having_means h a)
  have means := held r.out p _ means
  obtain ⟨rs, hrs, hx⟩ := rows_proj hr
  have picked : ∀ σ, Ask.pick (is.map col) (rowOf (r.out.foldl Part.having p).cols σ) =
      (r.out.map (Join.ev σ)).map Obj.a := by
    intro σ
    generalize r.out.foldl Part.having p = p' at hi
    clear hx hr hrs means
    generalize r.out = as at hi
    induction as generalizing is with
    | nil => cases hi; rfl
    | cons a as ih =>
      rw [List.mapM_cons] at hi
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hi
      obtain ⟨i, h1, js, h2, rfl⟩ := hi
      obtain ⟨hi, he⟩ := place_some h1
      have := ih js h2
      simp only [Ask.pick, List.map_cons] at this ⊢
      rw [this, val_rowOf hi, he]
  rw [hx]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨σ, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := (means.rows _ hrs y).mp hy
    refine ⟨(r.head, r.out.map (Join.ev σ)), (mem_derive_saidFirst hq _).mpr ⟨σ, h1, fun l hl τ ht => ?_, h2, rfl⟩,
      picked σ⟩
    exact h3 l hl τ fun v ⟨l', hl', hv⟩ => ht l' hl' v hv
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨σ, h1, h3, h2, rfl⟩ := (mem_derive_saidFirst hq f).mp hf
    exact ⟨_, (means.rows _ hrs _).mpr ⟨σ, ⟨⟨h1, h2⟩, fun l hl τ ht => h3 l hl τ fun l' hl' v hv => ht v ⟨l', hl', hv⟩⟩, rfl⟩,
      (picked σ).symm⟩

/-!
### A number of things as a query

A count, a sum, a greatest and a least of what one thing has are queries too (aggQuery), and stand in a question for a
fact type that no one declared (over).
-/
/-- A query with what stands for some of the fact types that it names. -/
def over (base : String → Option Query) : Query → Query
  | .name k => (base k).getD (.name k)
  | .sel s c v => .sel (over base s) c v
  | .starts s c v => .starts (over base s) c v
  | .contains s c v => .contains (over base s) c v
  | .cmp s i j => .cmp (over base s) i j
  | .startscol s i j => .startscol (over base s) i j
  | .containscol s i j => .containscol (over base s) i j
  | .proj s cs => .proj (over base s) cs
  | .pairwith s v => .pairwith (over base s) v
  | .flat s => .flat (over base s)
  | .join g h cs => .join (over base g) (over base h) cs
  | .joinon l r on cs => .joinon (over base l) (over base r) on cs
  | .minus l r => .minus (over base l) (over base r)
  | .union l r => .union (over base l) (over base r)
  | .count s c => .count (over base s) c
  | .fold f s c o => .fold f (over base s) c o

/-- What stands for a fact type is read as its facts are. -/
theorem rows_over (base : String → Option Query) (t : String → Option (List Row)) : ∀ q : Query,
    (over base q).rows t = q.rows fun k => match base k with | some b => b.rows t | none => t k := by
  intro q
  induction q with
  | name k => simp only [over, Query.rows]; cases base k <;> rfl
  | _ => simp only [over, Query.rows, *]

/-- What rows say of the value of each first column: what an aggregate folds the second to. -/
def folded (q : Query) : Agg.AggOp → Option Query
  | .count => some (.count q (col 0))
  | .sum => some (.fold .sum q (col 0) (col 1))
  | .avg => some (.fold .avg q (col 0) (col 1))
  | .min => some (.fold .min q (col 0) (col 1))
  | .max => some (.fold .max q (col 0) (col 1))
  | .calc _ => none

/-- The query of an aggregate over what one thing has, its answers where the consequent has them. -/
def aggQuery (a : Agg.ARule) : Option Query := do
  guard (a.nkey == 1 && decide (1 < a.jr.out.length) && decide (a.pos ≤ 1))
  let two ← folded (← queryOf a.jr) a.op
  return if a.pos = 0 then .proj two [col 1, col 0] else two

private theorem mem_mapM {α β : Type} {g : α → Option β} : ∀ {l : List α} {out : List β}, l.mapM g = some out →
    ∀ {y : β}, y ∈ out ↔ ∃ v ∈ l, g v = some y
  | [], _, h, y => by cases h; simp
  | v :: l, out, h, y => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    simp only [List.mem_cons, mem_mapM hzs, exists_eq_or_imp, hz, Option.some.injEq]
    exact or_congr_left eq_comm

private theorem mapM_some {α β : Type} (g : α → β) : ∀ l : List α, l.mapM (fun v => some (g v)) = some (l.map g)
  | [] => rfl
  | v :: l => by simp [List.mapM_cons, mapM_some g l]

/-- The text that a value is. -/
private def text : Obj → String
  | .a s => s
  | _ => ""

private theorem text_map (l : List String) : (l.map Obj.a).map text = l := by simp [Function.comp_def, text]

/-- The rows of a query are the facts' of the rule it is of, each once. -/
theorem rows_perm {P : List Fact} {a : Agg.ARule} {q : Query} {rs : List Row} (h : queryOf a.jr = some q)
    (wide : ∀ l ∈ a.jr.legs, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) (hr : q.rows (store P) = some rs) :
    rs.Perm ((a.rows P).map (·.map Obj.a)) := by
  have nd : rs.Nodup := by
    unfold queryOf at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨-, -, p, -, is, -, rfl⟩ := h
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Ask.onto, Option.map_eq_some_iff] at hr
    obtain ⟨-, -, y, -, rfl⟩ := hr
    exact nodup_ddS _
  refine (List.perm_ext_iff_of_nodup nd (List.pairwise_map.mpr ((nodup_ddS _).imp fun {r r'} hne h => hne (by
    rw [← text_map r, h, text_map])))).mpr fun x => ?_
  rw [answers h wide hr x]
  simp only [List.mem_map, mem_ddS]
  exact ⟨fun ⟨f, hf, he⟩ => ⟨_, ⟨f, hf, rfl⟩, he.symm⟩, fun ⟨_, ⟨f, hf, rfl⟩, he⟩ => ⟨f, hf, he.symm⟩⟩

/-- **A count, a sum, a greatest or a least is asked with the facts its rule derives**, where its fold answers a text for
every group and the same in any order of its values. -/
theorem agg_answers {P : List Fact} {a : Agg.ARule} {q : Query} {out : List Row} (h : aggQuery a = some q)
    (sym : a.Sym) (ok : a.answers P = true)
    (wide : ∀ l ∈ a.jr.legs, ∀ v, (l.ft, v) ∈ P → v.length = l.args.length) (hr : q.rows (store P) = some out)
    (x : Row) : x ∈ out ↔ ∃ f ∈ a.derive P, x = f.2.map Obj.a := by
  unfold aggQuery at h
  cases hg : (a.nkey == 1 && decide (1 < a.jr.out.length) && decide (a.pos ≤ 1)) with
  | false => rw [hg] at h; cases h
  | true =>
  rw [hg] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  simp only [guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    exists_const, true_and] at h
  obtain ⟨q0, hq, two, ht, rfl⟩ := h
  have single : a.op.single = false := by cases ho : a.op <;> simp_all [Agg.AggOp.single, folded]
  -- the rows, and their first two values
  let rowsA : List Row := (a.rows P).map (·.map Obj.a)
  have len : ∀ r ∈ a.rows P, 1 < r.length := by
    intro r hr'
    simp only [Agg.ARule.rows, mem_ddS, List.mem_map] at hr'
    obtain ⟨f, hf, rfl⟩ := hr'
    rw [Agg.derive_len hf]; exact h2
  have at_ : ∀ r ∈ a.rows P, ∀ i, i ≤ 1 → (col i).val (r.map Obj.a) = .a (r.getD i "") := by
    intro r hr' i hi
    have := len r hr'
    have hi' : i < r.length := by omega
    simp [Col.val, Col.of, col, hi', List.getD_eq_getElem?_getD]
  have key : ∀ r ∈ a.rows P, r.take a.nkey = [r.getD 0 ""] := by
    intro r hr'
    have := len r hr'
    rw [h1]
    match r, this with
    | x :: y :: r, _ => rfl
  -- a group's values
  have grp : ∀ (rs : List Row) (s : String), rs.Perm rowsA →
      ((Ask.group (col 0) rs (.a s)).map (col 1).val).Perm ((a.vals P [s]).map Obj.a) := by
    intro rs s hp
    have e : (Ask.group (col 0) rowsA (.a s)).map (col 1).val = (a.vals P [s]).map Obj.a := by
      have hv : a.vals P [s] = (((a.rows P).filter fun r => decide ([s] = r.take a.nkey))).map (·.getD 1 "") := by
        unfold Agg.ARule.vals
        rw [h1]
        exact Agg.filterMap_get 1 _ fun r hr' => len r (List.mem_filter.mp hr').1
      rw [hv]
      simp only [Ask.group, rowsA, List.filter_map, List.map_map]
      have hf : (a.rows P).filter ((fun r => decide ((col 0).val r = Obj.a s)) ∘ fun r => r.map Obj.a) =
          (a.rows P).filter fun r => decide ([s] = r.take a.nkey) := by
        apply List.filter_congr
        intro r hr'
        simp only [Function.comp, at_ r hr' 0 (by omega), key r hr', Obj.a.injEq, List.cons.injEq, and_true,
          decide_eq_decide]
        exact eq_comm
      rw [hf]
      exact List.map_congr_left fun r hr' => at_ r (List.mem_filter.mp hr').1 1 (by omega)
    rw [← e]
    exact (hp.filter _).map _
  have vkeys : ∀ (rs : List Row), rs.Perm rowsA → ∀ v, v ∈ ddS (rs.map (col 0).val) ↔ ∃ s, [s] ∈ a.keys P ∧ v = .a s := by
    intro rs hp v
    simp only [mem_ddS, List.mem_map, Agg.ARule.keys]
    constructor
    · rintro ⟨r, hr', rfl⟩
      obtain ⟨r', hm, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hr')
      exact ⟨r'.getD 0 "", ⟨r', hm, key r' hm⟩, at_ r' hm 0 (by omega)⟩
    · rintro ⟨s, ⟨r', hm, he⟩, rfl⟩
      rw [key r' hm, List.cons.injEq] at he
      exact ⟨_, hp.mem_iff.mpr (List.mem_map_of_mem hm), by rw [at_ r' hm 0 (by omega), he.1]⟩
  have kshape : ∀ k ∈ a.keys P, ∃ s, k = [s] := by
    intro k hk
    simp only [Agg.ARule.keys, mem_ddS, List.mem_map] at hk
    obtain ⟨r, hm, rfl⟩ := hk
    exact ⟨_, key r hm⟩
  -- what the fold answers for a group
  have folds : ∀ (rs : List Row) (s : String), rs.Perm rowsA → [s] ∈ a.keys P →
      ∃ w, evF a.fold (.q ((Ask.group (col 0) rs (.a s)).map (col 1).val)) = some (.a w) ∧
        a.fact? P [s] = some (a.head, a.place [s] w) := by
    intro rs s hp hk
    have hs : evF a.fold (.q ((Ask.group (col 0) rs (.a s)).map (col 1).val)) =
        evF a.fold (.q ((a.vals P [s]).map .a)) := by
      have hp' := grp rs s hp
      have he : ((Ask.group (col 0) rs (.a s)).map (col 1).val) =
          (((Ask.group (col 0) rs (.a s)).map (col 1).val).map text).map Obj.a := by
        rw [List.map_map]
        refine ((List.map_congr_left fun o ho => ?_).trans (List.map_id _)).symm
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp (hp'.mem_iff.mp ho)
        rfl
      have hy : (((Ask.group (col 0) rs (.a s)).map (col 1).val).map text).Perm (a.vals P [s]) := by
        have := hp'.map text
        rwa [text_map] at this
      rw [he]
      exact sym single _ _ hy
    have hans : (a.fact? P [s]).isSome := by
      unfold Agg.ARule.answers at ok
      rw [single] at ok
      exact List.all_eq_true.mp ok _ hk
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hans
    unfold Agg.ARule.fact? at hf ⊢
    rw [hs]
    split at hf
    · rename_i w hw
      exact ⟨w, hw, rfl⟩
    · cases hf
  -- the two columns
  have both_ : ∀ {o2 : List Row}, two.rows (store P) = some o2 → ∀ y, y ∈ o2 ↔
      ∃ s w, [s] ∈ a.keys P ∧ a.fact? P [s] = some (a.head, a.place [s] w) ∧ y = [.a s, .a w] := by
    intro o2 h2' y
    have fold_ : ∀ rs : List Row, rs.Perm rowsA → ∀ g : Obj → Option Row,
        (∀ s, [s] ∈ a.keys P → g (.a s) = (evF a.fold (.q ((Ask.group (col 0) rs (.a s)).map (col 1).val))).map
          fun w => [.a s, w]) →
        ∀ o2, (ddS (rs.map (col 0).val)).mapM g = some o2 → (y ∈ o2 ↔
          ∃ s w, [s] ∈ a.keys P ∧ a.fact? P [s] = some (a.head, a.place [s] w) ∧ y = [.a s, .a w]) := by
      intro rs hp g hg o2 hm
      rw [mem_mapM hm]
      constructor
      · rintro ⟨v, hv, hy⟩
        obtain ⟨s, hs, rfl⟩ := (vkeys rs hp v).mp hv
        obtain ⟨w, hw, hf⟩ := folds rs s hp hs
        rw [hg s hs, hw] at hy
        exact ⟨s, w, hs, hf, (Option.some.inj hy).symm⟩
      · rintro ⟨s, w, hs, hf, rfl⟩
        obtain ⟨w', hw, hf'⟩ := folds rs s hp hs
        have : w' = w := by
          have := Option.some.inj (hf'.symm.trans hf)
          simp only [Prod.mk.injEq, true_and, Agg.ARule.place] at this
          exact List.cons.inj (List.append_cancel_left this) |>.1
        exact ⟨_, (vkeys rs hp _).mpr ⟨s, hs, rfl⟩, by rw [hg s hs, hw, this]; rfl⟩
    have run := fun rs h => rows_perm (rs := rs) hq wide h
    cases ho : a.op with
    | «calc» f => rw [ho] at single; cases single
    | count =>
      rw [ho] at ht
      obtain rfl := Option.some.inj ht
      simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
      obtain ⟨rs, hrs, h2'⟩ := h2'
      split at h2'
      · refine fold_ rs (run rs hrs) (fun v => some [v, .a (toString (Ask.group (col 0) rs v).length)]) (fun s hs => ?_)
          o2 (by rw [← h2']; exact mapM_some _ _)
        have : a.fold = Agg.countF := by simp [Agg.ARule.fold, ho, Agg.AggOp.fold]
        rw [this]
        simp [Agg.countF, evF, prim_length, Nested.given_ntoa]
      · cases h2'
    | sum =>
      rw [ho] at ht
      obtain rfl := Option.some.inj ht
      simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
      obtain ⟨rs, hrs, h2'⟩ := h2'
      split at h2'
      · exact fold_ rs (run rs hrs) _ (fun s hs => by simp [Agg.ARule.fold, ho, Agg.AggOp.fold, Ask.Fold.form]) o2 h2'
      · cases h2'
    | avg =>
      rw [ho] at ht
      obtain rfl := Option.some.inj ht
      simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
      obtain ⟨rs, hrs, h2'⟩ := h2'
      split at h2'
      · exact fold_ rs (run rs hrs) _ (fun s hs => by simp [Agg.ARule.fold, ho, Agg.AggOp.fold, Ask.Fold.form]) o2 h2'
      · cases h2'
    | min =>
      rw [ho] at ht
      obtain rfl := Option.some.inj ht
      simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
      obtain ⟨rs, hrs, h2'⟩ := h2'
      split at h2'
      · exact fold_ rs (run rs hrs) _ (fun s hs => by simp [Agg.ARule.fold, ho, Agg.AggOp.fold, Ask.Fold.form]) o2 h2'
      · cases h2'
    | max =>
      rw [ho] at ht
      obtain rfl := Option.some.inj ht
      simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2'
      obtain ⟨rs, hrs, h2'⟩ := h2'
      split at h2'
      · exact fold_ rs (run rs hrs) _ (fun s hs => by simp [Agg.ARule.fold, ho, Agg.AggOp.fold, Ask.Fold.form]) o2 h2'
      · cases h2'
  -- what the aggregate derives
  have derived : ∀ f, f ∈ a.derive P ↔ ∃ s w, [s] ∈ a.keys P ∧ a.fact? P [s] = some (a.head, a.place [s] w) ∧
      f = (a.head, a.place [s] w) := by
    intro f
    simp only [Agg.ARule.derive, single, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, hf⟩
      obtain ⟨s, rfl⟩ := kshape k hk
      obtain ⟨w, rfl⟩ := Agg.fact?_place hf
      exact ⟨s, w, hk, hf, rfl⟩
    · rintro ⟨s, w, hk, hf, rfl⟩
      exact ⟨_, hk, hf⟩
  simp only [derived]
  split at hr
  · rename_i h0
    simp only [Query.rows, Option.bind_eq_bind, Option.bind_eq_some_iff, Ask.onto, Option.map_eq_some_iff] at hr
    obtain ⟨o2, h2', y, hy, rfl⟩ := hr
    obtain ⟨-, -, rfl⟩ := Ask.given_some hy
    simp only [mem_ddS, List.mem_map, both_ h2']
    constructor
    · rintro ⟨_, ⟨s, w, hk, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, w, hk, hf, rfl⟩, by simp [Agg.ARule.place, h0, Ask.pick, Col.val, Col.of, col]⟩
    · rintro ⟨_, ⟨s, w, hk, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, w, hk, hf, rfl⟩, by simp [Agg.ARule.place, h0, Ask.pick, Col.val, Col.of, col]⟩
  · rename_i h0
    have h1' : a.pos = 1 := by omega
    rw [both_ hr]
    constructor
    · rintro ⟨s, w, hk, hf, rfl⟩
      exact ⟨_, ⟨s, w, hk, hf, rfl⟩, by simp [Agg.ARule.place, h1']⟩
    · rintro ⟨_, ⟨s, w, hk, hf, rfl⟩, rfl⟩
      exact ⟨s, w, hk, hf, by simp [Agg.ARule.place, h1']⟩

end Core.Question
