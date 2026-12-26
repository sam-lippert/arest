import Ast.Says.Path
/-! Each kind of leg gives the ways in which it holds, and so a path gives just the ways in which all its legs hold. -/
namespace Ast
open Sq

variable {w : World} {M : Meaning}

/-- That a way of working out paths gives what they say, where it is told that it can. -/
def Solves (M : Meaning) (ask : Ask) (able : Able) : Prop :=
  ∀ path q after, able path q = some after → ∀ e, Alike e q →
    (∀ env, (∃ e' ∈ ask path e, Agrees e' env) ↔ Agrees e env ∧ ∀ leg ∈ path, Holds M leg.den env) ∧ ∀ e' ∈ ask path e, Alike e' after

theorem kind_den (o : Ob) : o.den.kind = o.kind := by simp [Obj.kind, Ob.kind, ← Ob.den_part, Ob.den_shown]

theorem Keeps.kind (keeps : Keeps w M) (h : Ob) : (M.look h.den).kind = (w.look h).kind := by rw [← keeps.look, kind_den]

/-- A leg whose first member stands for a kind has members. -/
theorem leg_items (leg : Ob) (k : (w.look (leg.part 1)).kind ≠ "") : leg.items = leg.part 1 :: leg.items.tail := by
  cases h : leg.items with
  | nil =>
    have : leg.part 1 = .nil := by simp [Ob.part, h]
    rw [this] at k
    exact absurd rfl k
  | cons x xs => simp [Ob.part, h]

theorem leg_den (leg : Ob) (k : (w.look (leg.part 1)).kind ≠ "") : leg.den = .seq ((leg.part 1).den :: leg.items.tail.map Ob.den) := by
  rw [Ob.den_eq_seq]
  have h := leg_items leg k
  refine ⟨?_, by rw [h]; simp⟩
  cases a : leg.atomic with
  | false => rfl
  | true => cases leg <;> simp_all [Ob.items, Ob.atomic]

theorem all_good {ts : List Ob} (g : goodTerms ts = true) : ∀ t ∈ ts, goodTerm t = true := by simpa [goodTerms] using g

/-! ### A fact type -/

theorem column_den (row c : Ob) : (column row c).den = colOf row.den c.den := by
  unfold column
  cases a : c.atomic with
  | true =>
    simp only [ite_true, Ob.den_part, ← Ob.den_number]
    cases c <;> simp_all [Ob.atomic, Ob.den, colOf]
  | false =>
    have e : c.den = .seq (c.items.map Ob.den) := (Ob.den_eq_seq c _).2 ⟨a, rfl⟩
    have n : (((c.items.map fun c => row.part c.number).any Ob.isNil) = true) ↔ ∃ d ∈ c.items.map Ob.den, row.den.part d.number = .nil := by
      simp only [List.any_eq_true, List.mem_map, Ob.isNil_iff]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, n⟩; exact ⟨_, ⟨d, hd, rfl⟩, by rwa [Ob.den_part, ← Ob.den_number] at n⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, n⟩; exact ⟨_, ⟨d, hd, rfl⟩, by rwa [Ob.den_part, ← Ob.den_number]⟩
    simp only [Bool.false_eq_true, ite_false, each_eq, any_eq]
    rw [e, colOf]
    by_cases h : ∃ d ∈ c.items.map Ob.den, row.den.part d.number = .nil
    · rw [if_pos (n.2 h), if_pos h]; rfl
    · rw [if_neg (fun k => h (n.1 k)), if_neg h]
      simp [Ob.den_part, Ob.den_number, Function.comp_def]

theorem known_agree (cs vs : List Ob) (row : Obj) (h : ∀ p ∈ cs.zip vs, p.2.den ≠ .nil → colOf row p.1.den = p.2.den) :
    ∀ p ∈ known cs vs, row.part p.1.number = p.2.den := by
  intro p hp
  simp only [known, gather_eq, zip_eq, List.mem_flatMap, Prod.exists] at hp
  obtain ⟨c, v, hcv, hp⟩ := hp
  split at hp
  · simp at hp
  · rename_i hv
    have e := h (c, v) hcv (by simpa [← Ob.isNil_iff] using hv)
    split at hp
    · rename_i ca
      simp only [List.mem_singleton] at hp
      subst hp
      rw [← Ob.den_number]
      cases c <;> simp_all [Ob.atomic, Ob.den, colOf]
    · rename_i ca
      have : c.den = .seq (c.items.map Ob.den) := (Ob.den_eq_seq c _).2 ⟨by simpa using ca, rfl⟩
      rw [this, colOf] at e
      split at e
      · exact absurd e.symm (by simpa [← Ob.isNil_iff] using hv)
      rw [eq_comm, Ob.den_eq_seq] at e
      obtain ⟨-, e⟩ := e
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip, Nat.lt_min] at hi
      have := congrArg (·[i]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1, List.getElem?_eq_getElem hi.2, Option.map_some, Option.some.injEq, Ob.den_number] at this
      simpa using this.symm

theorem rows_has (keeps : Keeps w M) (t : Ob) (cs vs : List Ob) (row : Obj) (hr : M.rows t.den row)
    (h : ∀ p ∈ cs.zip vs, p.2.den ≠ .nil → colOf row p.1.den = p.2.den) : ∃ c ∈ rowsOf w.file t cs vs, (c.part 3).den = row := by
  refine keeps.all t _ _ row hr ?_
  intro p hp
  have e : (((known cs vs).map (·.1)).zip ((known cs vs).map (·.2))) = known cs vs := by
    generalize known cs vs = kv
    induction kv with
    | nil => rfl
    | cons p kv ih => simp [ih]
  simp only [each_eq, e] at hp
  exact known_agree cs vs row h p hp

theorem values_agree {e : Ob} {env : Env} (a : Agrees e env) {ts cs : List Ob} (g : ∀ t ∈ ts, goodTerm t = true) (row : Obj)
    (h : cs.map (fun c => colOf row c.den) = ts.map fun t => mean env t.den) :
    ∀ p ∈ cs.zip (values ts e), p.2.den ≠ .nil → colOf row p.1.den = p.2.den := by
  intro p hp k
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [values, each_eq, List.length_zip, List.length_map, Nat.lt_min] at hi
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1, List.getElem?_eq_getElem hi.2, Option.map_some, Option.some.injEq] at this
  simp only [values, each_eq, List.getElem_zip, List.getElem_map] at k ⊢
  rw [this, value_mean a (g _ (List.getElem_mem hi.2)) k]

theorem ownColumn_eq (o : Ob) : ownColumn o = (o.part 4).part 1 := by
  simp only [ownColumn, Ob.part, show ((1 : Nat) == 0) = false from rfl]
  cases ((if ((4 : Nat) == 0) = true then Ob.nil else o.items.getD (4 - 1) .nil)).items <;> rfl

theorem full_den (own flag row : Ob) : full own flag row = true ↔ Full own.den flag.den row.den := by
  unfold full Full
  rw [Ob.atomic_den, Ob.den_number, ← Ob.den_part]
  cases own.atomic with
  | false => simp
  | true =>
    by_cases f : flag.isNil = true
    · have f' : flag.den = .nil := (Ob.isNil_iff _).1 f
      simp only [f, f', ite_true, Bool.not_true, Bool.false_or, forall_const, ne_eq, ← Ob.isNil_iff]; simp
    · have f' : flag.den ≠ .nil := by rwa [ne_eq, ← Ob.isNil_iff]
      simp [f, f', Ob.beq_iff]

theorem fact_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "fact") (f : factFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (factJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables leg.items.tail) q) := by
  simp only [factFits, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨g, len⟩ := f
  have g := all_good g
  have km := keeps.kind (leg.part 1)
  rw [leg_den leg (by rw [k]; decide)]
  simp only [factJoin, pick_eq]
  have o_den := keeps.look (leg.part 1)
  generalize ho : w.look (leg.part 1) = o at *
  have part_den : ∀ i, (M.look (leg.part 1).den).part i = (o.part i).den := by intro i; rw [← o_den, Ob.den_part]
  have cs_den : ((M.look (leg.part 1).den).part 3).items = (o.part 3).items.map Ob.den := by rw [part_den, Ob.den_items]
  refine join_says g al (by rw [km, k]; decide) ?_ ?_
  · intro v hv
    simp only [gather_eq, List.mem_flatMap] at hv
    obtain ⟨c, hc, hv⟩ := hv
    simp only [factOf', ownColumn_eq, each_eq, any_eq] at hv
    split at hv
    · simp at hv
    · rename_i own
      simp only [Bool.not_eq_true', Bool.not_eq_false] at own
      split at hv
      · simp at hv
      · rename_i full
        simp only [List.mem_singleton] at hv
        subst hv
        have full' : ∀ x ∈ (o.part 3).items.map (column (c.part 3)), x.den ≠ .nil := by
          intro x hx n
          exact full (List.any_eq_true.2 ⟨x, hx, (Ob.isNil_iff x).2 n⟩)
        refine ⟨by simp [len], by simpa using full', ?_⟩
        rw [pop.fact _ (by rw [km, k])]
        refine ⟨(c.part 3).den, by rw [part_den]; exact keeps.some _ _ _ c hc, ?_, ?_, ?_⟩
        · rw [cs_den]; simp [column_den, Function.comp_def]
        · simpa using full'
        · rw [part_den, part_den, ← Ob.den_part]
          exact (full_den _ _ _).1 own
  · intro env a hp
    obtain ⟨row, hr, hx, hn, hown⟩ := (pop.fact _ (by rw [km, k]) _).1 hp
    rw [part_den] at hr
    rw [cs_den, List.map_map] at hx
    have hx' : (o.part 3).items.map (fun c => colOf row c.den) = leg.items.tail.map fun t => mean env t.den := hx.symm
    obtain ⟨c, hc, rfl⟩ := rows_has keeps (o.part 2) (o.part 3).items (values leg.items.tail e) row hr (values_agree a g row hx')
    have ev : ((o.part 3).items.map (column (c.part 3))).map Ob.den = leg.items.tail.map fun t => mean env t.den := by
      rw [← hx']; simp [column_den, Function.comp_def]
    refine ⟨.ofList ((o.part 3).items.map (column (c.part 3))), ?_, by simpa using ev⟩
    rw [gather_eq, List.mem_flatMap]
    refine ⟨c, hc, ?_⟩
    simp only [factOf', ownColumn_eq, each_eq, any_eq]
    rw [if_neg, if_neg]
    · simp
    · intro n
      obtain ⟨x, hx1, hx2⟩ := List.any_eq_true.1 n
      refine hn x.den ?_ ((Ob.isNil_iff x).1 hx2)
      rw [← ev]; exact List.mem_map_of_mem hx1
    · intro n
      rw [part_den, part_den, ← Ob.den_part] at hown
      simp [(full_den _ _ _).2 hown] at n

/-! ### A type -/

theorem own_den (p row : Ob) : ownIs p row = true ↔ Full (p.den.part 3) (p.den.part 4) row.den := by
  rw [← Ob.den_part, ← Ob.den_part]; exact full_den _ _ _

theorem type_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "type") (f : typeFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (typeJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables leg.items.tail) q) := by
  simp only [typeFits, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨g, len⟩ := f
  have g := all_good g
  have km := keeps.kind (leg.part 1)
  have li := leg_items (w := w) leg (by rw [k]; decide)
  rw [leg_den leg (by rw [k]; decide)]
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 len
  have p2 : leg.part 2 = t := by
    have : leg.items = [leg.part 1, t] := by rw [← ht]; exact li
    rw [Ob.part, this]; rfl
  rw [ht] at g ⊢
  have gt := g t (.head _)
  have o_den := keeps.look (leg.part 1)
  have hP := pop.type (leg.part 1).den (by rw [km, k])
  generalize ho : w.look (leg.part 1) = o at *
  rw [← o_den] at hP
  have mem_o : ∀ p : Ob, p ∈ o.items.tail → p.den ∈ o.den.items.tail := by
    intro p hp; rw [Ob.den_items, ← List.map_tail]; exact List.mem_map_of_mem hp
  have o_mem : ∀ p ∈ o.den.items.tail, ∃ p' ∈ o.items.tail, p'.den = p := by
    intro p hp; rw [Ob.den_items, ← List.map_tail] at hp; exact List.mem_map.1 hp
  -- what is found is of the type, and what is of the type and agrees is found
  have sound : ∀ x ∈ o.items.tail.flatMap (fun p => ((rowsOf w.file (p.part 1) [p.part 2] [value t e]).filter fun c => ownIs p (c.part 3)).map fun c => column (c.part 3) (p.part 2)),
      x.den ≠ .nil → M.P (leg.part 1).den [x.den] := by
    intro x hx n
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hc, own⟩ := List.mem_filter.1 hc
    rw [hP]
    exact ⟨_, rfl, n, p.den, mem_o p hp, (c.part 3).den, by rw [← Ob.den_part]; exact keeps.some _ _ _ c hc, by rw [column_den, ← Ob.den_part p 2],
      (own_den p (c.part 3)).1 own⟩
  have complete : ∀ x : Obj, M.P (leg.part 1).den [x] → ((value t e).den ≠ .nil → (value t e).den = x) →
      ∃ y ∈ o.items.tail.flatMap (fun p => ((rowsOf w.file (p.part 1) [p.part 2] [value t e]).filter fun c => ownIs p (c.part 3)).map fun c => column (c.part 3) (p.part 2)),
        y.den = x ∧ x ≠ .nil := by
    intro x hx hv
    obtain ⟨y, hy, n, p, hp, row, hr, hc, own⟩ := (hP _).1 hx
    obtain rfl : x = y := by simpa using hy
    obtain ⟨p, hp', rfl⟩ := o_mem p hp
    rw [← Ob.den_part] at hr hc
    obtain ⟨c, hc', rfl⟩ := rows_has keeps (p.part 1) [p.part 2] [value t e] row hr (by
      intro z hz n
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hz
      subst hz
      exact hc.symm.trans (hv n).symm)
    exact ⟨_, List.mem_flatMap.2 ⟨p, hp', List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc', (own_den p (c.part 3)).2 own⟩, rfl⟩⟩, by rw [column_den, hc], n⟩
  simp only [typeJoin, p2, each_eq, gather_eq, keep_eq, pick_eq]
  generalize o.items.tail.flatMap (fun p => ((rowsOf w.file (p.part 1) [p.part 2] [value t e]).filter fun c => ownIs p (c.part 3)).map fun c => column (c.part 3) (p.part 2)) = found at sound complete ⊢
  split
  · rename_i nv
    have nv := (Ob.isNil_iff _).1 nv
    have := join_says (facts := (distinct (found.filter fun x => !x.isNil)).map fun x => .ofList [x]) (h := (leg.part 1).den) g al
      (by rw [km, k]; decide) (by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have hx := List.mem_filter.1 (mem_of_distinct hx)
        have n : x.den ≠ .nil := by rw [ne_eq, ← Ob.isNil_iff]; simpa using hx.2
        exact ⟨rfl, by simpa using n, by simpa using sound x hx.1 n⟩) (by
        intro env a hp
        obtain ⟨y, hy, ey, n⟩ := complete _ hp (fun n => absurd nv n)
        have ny : y ∈ found.filter fun x => !x.isNil := by
          have : y.isNil = false := by rw [← ey] at n; simpa [← Ob.isNil_iff] using n
          rw [List.mem_filter]; exact ⟨hy, by rw [this]; rfl⟩
        obtain ⟨z, hz, ez⟩ := distinct_has ny
        exact ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, by simp [ez, ey]⟩)
    rw [List.filterMap_map] at this
    exact this
  · rename_i nv
    have nv : (value t e).den ≠ .nil := by rw [ne_eq, ← Ob.isNil_iff]; exact nv
    have same : ∀ i, Has (mark (variables [t]) q) i ↔ Has q i := by
      intro i
      rw [has_mark _ _ (by
        intro u hu ua
        have := (mem_variables [t] u.number).1 ⟨u, hu, ua, rfl⟩
        obtain ⟨u', hu', ua', e'⟩ := this
        rw [← e']; exact ((goodTerm_iff u').1 (g u' hu')).1 ua'), mem_variables]
      refine ⟨?_, .inl⟩
      rintro (h | ⟨u, hu, ua, rfl⟩)
      · exact h
      · obtain rfl : u = t := by simpa using hu
        rw [← alike_iff.1 al]
        rw [value_part, ite_eq_left ua] at nv
        exact nv
    have says : ∀ env, Holds M (.seq ((leg.part 1).den :: [t].map Ob.den)) env ↔ M.P (leg.part 1).den [mean env t.den] := by
      intro env; rw [holds_fact M _ _ _ (by rw [km, k]; decide)]; rfl
    split
    · rename_i mem
      obtain ⟨y, hy, ey⟩ := (member_iff _ _).1 mem
      refine ⟨fun env => ?_, ?_⟩
      · rw [says]
        constructor
        · rintro ⟨e', he, a⟩
          obtain rfl : e' = e := by simpa using he
          refine ⟨a, ?_⟩
          rw [← value_mean a gt nv, ← ey]
          exact sound y hy (ey ▸ nv)
        · exact fun ⟨a, _⟩ => ⟨e, by simp, a⟩
      · intro e' he
        obtain rfl : e' = e := by simpa using he
        rw [alike_iff]; intro i; rw [same, alike_iff.1 al]
    · rename_i mem
      refine ⟨fun env => ?_, by simp⟩
      rw [says]
      constructor
      · rintro ⟨e', he, -⟩; simp at he
      · rintro ⟨a, hp⟩
        obtain ⟨y, hy, ey, -⟩ := complete _ hp fun n => value_mean a gt n
        exact absurd ((member_iff _ _).2 ⟨y, hy, by rw [ey, value_mean a gt nv]⟩) mem

/-! ### What only restricts -/

theorem holds_other (M : Meaning) (h : Obj) (a b : List Obj) (env : Env) (k : (M.look h).kind = "other") :
    Holds M (.seq [h, .seq a, .seq b]) env ↔ a.map (mean env) ≠ b.map (mean env) := by
  unfold Holds; simp [k]
theorem holds_none (M : Meaning) (h : Obj) (a b : List Obj) (env : Env) (k : (M.look h).kind = "none") :
    Holds M (.seq [h, .seq a, .seq b]) env ↔ ¬ ∃ env', (∀ v ∈ b, mean env' v = mean env v) ∧ ∀ leg ∈ a, Holds M leg env' := by
  rw [Holds.eq_def]; simp [k, holdAll_iff]

theorem beforeAtom_den {a b a' b' : Ob} (h : a.den = a'.den) (k : b.den = b'.den) : beforeAtom a b = beforeAtom a' b' := by
  have at' : ∀ {a a' : Ob}, a.den = a'.den → a.atomic = a'.atomic ∧ a.shown = a'.shown := fun {a a'} h =>
    ⟨by rw [← Ob.atomic_den, h, Ob.atomic_den], by rw [← Ob.den_shown, h, Ob.den_shown]⟩
  simp only [beforeAtom, numeral, (at' h).1, (at' h).2, (at' k).1, (at' k).2]
theorem beforeAll_den : ∀ {xs ys xs' ys' : List Ob}, xs.map Ob.den = xs'.map Ob.den → ys.map Ob.den = ys'.map Ob.den → beforeAll xs ys = beforeAll xs' ys' := by
  intro xs ys xs' ys' h k
  have len : xs.length = xs'.length ∧ ys.length = ys'.length := ⟨by simpa using congrArg List.length h, by simpa using congrArg List.length k⟩
  unfold beforeAll
  simp only [find?, keep_eq, zip_eq, len.1, len.2]
  have go : ∀ {xs ys xs' ys' : List Ob}, xs.map Ob.den = xs'.map Ob.den → ys.map Ob.den = ys'.map Ob.den →
      (match (xs.zip ys).filter (fun (x, y) => !(x == y)) with | (x, y) :: _ => some (beforeAtom x y) | [] => none) =
      (match (xs'.zip ys').filter (fun (x, y) => !(x == y)) with | (x, y) :: _ => some (beforeAtom x y) | [] => none) := by
    intro xs
    induction xs with
    | nil => intro ys xs' ys' h k; cases xs' <;> simp_all
    | cons x xs ih =>
      intro ys xs' ys' h k
      match xs', h with
      | x' :: xs', h =>
        match ys, ys', k with
        | [], [], _ => simp
        | y :: ys, y' :: ys', k =>
          simp only [List.map_cons, List.cons.injEq] at h k
          have e : (x == y) = (x' == y') := by rw [Bool.eq_iff_iff, Ob.beq_iff, Ob.beq_iff, h.1, k.1]
          simp only [List.zip_cons_cons, List.filter_cons, e]
          cases x' == y' with
          | false => simp [beforeAtom_den h.1 k.1]
          | true => simpa using ih h.2 k.2
  have := go h k
  revert this
  generalize (xs.zip ys).filter (fun (x, y) => !(x == y)) = l
  generalize (xs'.zip ys').filter (fun (x, y) => !(x == y)) = l'
  intro this
  match l, l', this with
  | [], [], _ => rfl
  | (x, y) :: r, (x', y') :: r', h => simpa using h
theorem before_den {a b a' b' : Ob} (h : a.den = a'.den) (k : b.den = b'.den) : before a b = before a' b' := by
  have at' : ∀ {a a' : Ob}, a.den = a'.den → (atoms a).map Ob.den = (atoms a').map Ob.den := by
    intro a a' h
    have : a.atomic = a'.atomic := by rw [← Ob.atomic_den, h, Ob.atomic_den]
    unfold atoms; rw [this]; split
    · simp [h]
    · rw [← Ob.den_items, h, Ob.den_items]
  exact beforeAll_den (at' h) (at' k)

theorem seq_den {x : Ob} (h : x.atomic = false) : x.den = .seq (x.items.map Ob.den) := (Ob.den_eq_seq x _).2 ⟨h, rfl⟩
theorem three {leg : Ob} (n : leg.items.length = 3) (a2 : (leg.part 2).atomic = false) (a3 : (leg.part 3).atomic = false) :
    leg.den = .seq [(leg.part 1).den, .seq ((leg.part 2).items.map Ob.den), .seq ((leg.part 3).items.map Ob.den)] := by
  match h : leg.items, n with
  | [x, y, z], _ =>
    have h1 : leg.part 1 = x := by simp [Ob.part, h]
    have h2 : leg.part 2 = y := by simp [Ob.part, h]
    have h3 : leg.part 3 = z := by simp [Ob.part, h]
    have : leg.atomic = false := by cases leg <;> simp_all [Ob.items, Ob.atomic]
    rw [seq_den this, h, h1, ← seq_den a2, ← seq_den a3, h2, h3]
    rfl

theorem all_known {ts : List Ob} {e : Ob} : allKnown ts e = true ↔ ∀ t ∈ ts, (value t e).den ≠ .nil := by simp [allKnown, known_iff]

theorem values_mean {e : Ob} {env : Env} (a : Agrees e env) {ts : List Ob} (g : ∀ t ∈ ts, goodTerm t = true)
    (k : ∀ t ∈ ts, (value t e).den ≠ .nil) : (values ts e).map Ob.den = (ts.map Ob.den).map (mean env) := by
  simp only [values, each_eq, List.map_map]
  exact List.map_congr_left fun t h => value_mean a (g t h) (k t h)

theorem alike_all {ts : List Ob} {e q : Ob} (al : Alike e q) (k : allKnown ts q = true) : ∀ t ∈ ts, (value t e).den ≠ .nil := by
  intro t h
  rw [← known_iff, alike_known al]
  exact (by simpa [allKnown] using k : ∀ t ∈ ts, isKnown q t = true) t h

/-- A leg that only speaks of what is known leaves what is known as it is. -/
theorem mark_known {ts : List Ob} {q : Ob} (g : ∀ t ∈ ts, goodTerm t = true) (k : ∀ t ∈ ts, (value t q).den ≠ .nil) :
    Alike (mark (variables ts) q) q := by
  rw [alike_iff]; intro i
  rw [has_mark _ _ (by
    intro u hu ua
    obtain ⟨u', hu', ua', e'⟩ := (mem_variables ts u.number).1 ⟨u, hu, ua, rfl⟩
    rw [← e']; exact ((goodTerm_iff u').1 (g u' hu')).1 ua'), mem_variables]
  refine ⟨?_, .inl⟩
  rintro (h | ⟨u, hu, ua, rfl⟩)
  · exact h
  · have := k u hu
    rwa [value_part, ite_eq_left ua] at this

theorem alike_symm {e q : Ob} (h : Alike e q) : Alike q e := fun i => (h i).symm
theorem alike_trans {e q r : Ob} (h : Alike e q) (h' : Alike q r) : Alike e r := fun i => (h i).trans (h' i)

theorem keep_gives {found : List Ob} {leg : Obj} {e q' : Ob} (S : Env → Prop) (says : ∀ env, Agrees e env → (Holds M leg env ↔ S env))
    (al : Alike e q') (h : (found = [e] ∧ ∀ env, Agrees e env → S env) ∨ (found = [] ∧ ∀ env, Agrees e env → ¬ S env)) : Gives M found e leg q' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨fun env => ⟨?_, fun ⟨a, _⟩ => ⟨e, by simp, a⟩⟩, by simpa using al⟩
    rintro ⟨e', he, a⟩
    obtain rfl : e' = e := by simpa using he
    exact ⟨a, (says env a).2 (h env a)⟩
  · refine ⟨fun env => ⟨by simp, fun ⟨a, hh⟩ => absurd ((says env a).1 hh) (h env a)⟩, by simp⟩

theorem other_gives (keeps : Keeps w M) {ask : Ask} {able : Able} {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "other") (f : otherFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (otherJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables ((leg.part 2).items ++ (leg.part 3).items)) q) := by
  simp only [otherFits, otherReady, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at f
  obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, g2⟩, g3⟩, k2, k3⟩ := f
  have g2 := all_good g2
  have g3 := all_good g3
  have e2 := alike_all al k2
  have e3 := alike_all al k3
  rw [three n a2 a3]
  refine keep_gives (fun env => (values (leg.part 2).items e).map Ob.den ≠ (values (leg.part 3).items e).map Ob.den) ?_ ?_ ?_
  · intro env a
    rw [holds_other M _ _ _ _ (by rw [keeps.kind, k]), values_mean a g2 e2, values_mean a g3 e3]
  · refine alike_trans al (alike_symm (mark_known ?_ ?_))
    · intro t ht; exact (List.mem_append.1 ht).elim (g2 t) (g3 t)
    · intro t ht
      exact (List.mem_append.1 ht).elim (fun h => (all_known.1 k2) t h) (fun h => (all_known.1 k3) t h)
  · simp only [otherJoin]
    split
    · rename_i h
      refine .inr ⟨rfl, fun _ _ n => n ?_⟩
      have := (Ob.beq_iff _ _).1 h
      rw [Ob.den_ofList, Ob.den_ofList] at this
      injection this
    · rename_i h
      refine .inl ⟨rfl, fun _ _ n => h ((Ob.beq_iff _ _).2 ?_)⟩
      rw [Ob.den_ofList, Ob.den_ofList, n]

theorem less_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "precedes") (f : lessFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (lessJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables leg.items.tail) q) := by
  simp only [lessFits, lessReady, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨g, n⟩, kn⟩ := f
  have g := all_good g
  have ke := alike_all al kn
  have km := keeps.kind (leg.part 1)
  obtain ⟨a, b, ab⟩ : ∃ a b, leg.items.tail = [a, b] := by
    match leg.items.tail, n with | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [leg_den leg (by rw [k]; decide), ab]
  refine keep_gives (fun _ => before (value a e) (value b e) = true) (fun env ag => ?_) (alike_trans al (alike_symm ?_)) ?_
  · rw [holds_fact M _ _ _ (by rw [km, k]; decide), pop.less _ (by rw [km, k])]
    rw [ab] at g ke
    have ma := value_mean ag (g a (by simp)) (ke a (by simp))
    have mb := value_mean ag (g b (by simp)) (ke b (by simp))
    simp only [PrecedesSays, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
      rwa [before_den (a' := x.toOb) (b' := y.toOb) (by rw [ma, hx, den_toOb]) (by rw [mb, hy, den_toOb])]
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, by rwa [← before_den (a := value a e) (b := value b e) (by rw [ma, den_toOb]) (by rw [mb, den_toOb])]⟩
  · rw [← ab]; exact mark_known g (all_known.1 kn)
  · simp only [lessJoin, ab, values, each_eq, List.map_cons, List.map_nil]
    split
    · rename_i h; exact .inl ⟨rfl, fun _ _ => h⟩
    · rename_i h; exact .inr ⟨rfl, fun _ _ => h⟩

theorem only_part (vs : List Ob) (e : Ob) (i : Nat) (hv : ∀ v ∈ vs, isVariable v = true) :
    ((only vs e).part i).den = if ∃ v ∈ vs, v.number = i then (e.part i).den else .nil := by
  simp only [only, each_eq, part_ofList]
  by_cases hi : i = 0
  · subst hi
    have : ¬ ∃ v ∈ vs, v.number = 0 := by
      rintro ⟨v, h, n⟩; have := hv v h; simp [isVariable, n] at this
    simp [this]
  · simp only [hi, ite_false, List.getD_eq_getElem?_getD, List.getElem?_map]
    have at' : (numbered e.items)[i - 1]? = (e.items[i - 1]?).map fun x => (i, x) := by
      simp only [numbered, countFrom_eq, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
      cases e.items[i - 1]? <;> simp; omega
    have mem : (any (fun v => v.number == i) vs) = true ↔ ∃ v ∈ vs, v.number = i := by simp
    have pe : e.part i = (e.items[i - 1]?).getD .nil := by simp [Ob.part, hi]
    rw [at', pe]
    cases e.items[i - 1]? with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      by_cases m : (any (fun v => v.number == i) vs) = true
      · rw [ite_eq_left m, ite_eq_left (mem.1 m)]
      · rw [ite_eq_right m, ite_eq_right (fun h => m (mem.2 h))]; simp

/-- A way that is only of some variables agrees with just the values that are the same there as some with which the way agrees. -/
theorem agrees_only {vs : List Ob} {e : Ob} (hv : ∀ v ∈ vs, isVariable v = true) {env : Env} (a : Agrees e env)
    (k : ∀ v ∈ vs, (value v e).den ≠ .nil) (env' : Env) :
    Agrees (only vs e) env' ↔ ∀ v ∈ vs.map Ob.den, mean env' v = mean env v := by
  have var : ∀ v ∈ vs, v.atomic = true ∧ v.number ≠ 0 := by
    intro v h; have := hv v h; simpa [isVariable] using this
  constructor
  · intro a' v h
    obtain ⟨v, hm, rfl⟩ := List.mem_map.1 h
    clear h
    have h := hm
    obtain ⟨va, vn⟩ := var v h
    have kv := k v h
    rw [value_part, ite_eq_left va] at kv
    rw [mean_den, mean_den, ite_eq_left va, ite_eq_left va]
    have p := only_part vs e v.number hv
    rw [ite_eq_left ⟨v, h, rfl⟩] at p
    rw [← a' _ vn (by rw [p]; exact kv), p, a _ vn kv]
  · intro h i hi n
    rw [only_part vs e i hv] at n ⊢
    split at n
    · rename_i ex
      rw [ite_eq_left ex]
      obtain ⟨v, hm, rfl⟩ := ex
      have := h _ (List.mem_map_of_mem hm)
      rw [mean_den, mean_den, ite_eq_left (var v hm).1, ite_eq_left (var v hm).1] at this
      rw [this]; exact a _ hi n
    · exact absurd rfl n

theorem alike_only {vs : List Ob} {e q : Ob} (hv : ∀ v ∈ vs, isVariable v = true) (al : Alike e q) : Alike (only vs e) (only vs q) := by
  rw [alike_iff]; intro i
  simp only [Has, only_part vs _ i hv]
  split
  · exact alike_iff.1 al i
  · rfl

/-! ### Paths within a leg -/

theorem den_mem {ls : List Ob} {S : Obj → Prop} : (∀ leg ∈ ls.map Ob.den, S leg) ↔ ∀ leg ∈ ls, S leg.den := by simp

theorem none_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (again : Solves M ask able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "none") (f : noneFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (noneJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables (leg.part 3).items) q) := by
  simp only [noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq, List.all_eq_true, Option.isSome_iff_exists] at f
  obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, hv⟩, k3⟩, after, ab⟩ := f
  have e3 := alike_all al k3
  have g3 : ∀ t ∈ (leg.part 3).items, goodTerm t = true := by
    intro t h; have := hv t h; simp only [isVariable, Bool.and_eq_true] at this; simp [goodTerm, this.1, this.2]
  rw [three n a2 a3]
  have s := again _ _ _ ab (only (leg.part 3).items e) (alike_only hv al)
  refine keep_gives (fun env => ¬ ∃ e' ∈ ask (leg.part 2).items (only (leg.part 3).items e), True) ?_ ?_ ?_
  · intro env a
    rw [holds_none M _ _ _ _ (by rw [keeps.kind, k])]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨env', h1, h2⟩
      obtain ⟨e', he, -⟩ := (s.1 env').2 ⟨(agrees_only hv a e3 env').2 h1, den_mem.1 h2⟩
      exact ⟨e', he, trivial⟩
    · rintro ⟨e', he, -⟩
      have a' : Agrees e' fun i => (e'.part i).den := fun i _ _ => rfl
      obtain ⟨h1, h2⟩ := (s.1 _).1 ⟨e', he, a'⟩
      exact ⟨_, (agrees_only hv a e3 _).1 h1, den_mem.2 h2⟩
  · exact alike_trans al (alike_symm (mark_known g3 (all_known.1 k3)))
  · simp only [noneJoin]
    cases h : ask (leg.part 2).items (only (leg.part 3).items e) with
    | nil => left; simp
    | cons x xs => right; simp

theorem agrees_congr {e e' : Ob} (h : e.den = e'.den) {env : Env} : Agrees e env ↔ Agrees e' env := by
  simp only [Agrees, Ob.den_part, h]
theorem has_congr {e e' : Ob} (h : e.den = e'.den) {i : Nat} : Has e i ↔ Has e' i := by simp only [Has, Ob.den_part, h]

theorem constant_number : (Obj.atom "CONST").number = 0 := by
  have h : "CONST".isNat = false := by
    rw [Bool.eq_false_iff]; intro h; rw [String.isNat_iff] at h; simp at h
  simp [Obj.number, String.toNat?_eq_none h]

/-- What the check says of one leg whose terms are good: its name has facts of its own, and all its variables are known after it. -/
def Single (M : Meaning) (able : Able) : Prop := ∀ (x : Ob) ts q after, goodTerms ts = true → able [.ofList (x :: ts)] q = some after →
  ((M.look x.den).kind ≠ "none" ∧ (M.look x.den).kind ≠ "other" ∧ (M.look x.den).kind ≠ "count") ∧ after = mark (variables ts) q

theorem any_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) (again : Solves M ask able) (single : Single M able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "any") (f : anyFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (anyJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables leg.items.tail) q) := by
  simp only [anyFits, Bool.and_eq_true, all_eq, List.all_eq_true, Option.isSome_iff_exists] at f
  obtain ⟨g, f⟩ := f
  have km := keeps.kind (leg.part 1)
  rw [leg_den leg (by rw [k]; decide)]
  have o_den := keeps.look (leg.part 1)
  have hP := pop.any (leg.part 1) k leg.items.tail q g f
  generalize ho : w.look (leg.part 1) = o at *
  have each : ∀ x ∈ o.items.tail, (∀ env, (∃ e' ∈ ask [.ofList (x :: leg.items.tail)] e, Agrees e' env) ↔
        Agrees e env ∧ M.P x.den ((leg.items.tail.map Ob.den).map (mean env))) ∧
      ∀ e' ∈ ask [.ofList (x :: leg.items.tail)] e, Alike e' (mark (variables leg.items.tail) q) := by
    intro x hx
    obtain ⟨after, ab⟩ := f x hx
    obtain ⟨kinds, rfl⟩ := single _ _ _ _ g ab
    have s := again _ _ _ ab e al
    refine ⟨fun env => ?_, s.2⟩
    rw [s.1]
    simp only [List.mem_singleton, forall_eq, Ob.den_ofList, List.map_cons]
    rw [holds_fact M _ _ _ kinds]
  have o_mem : ∀ p, p ∈ o.den.items.tail ↔ ∃ p' ∈ o.items.tail, p'.den = p := by
    intro p; rw [Ob.den_items, ← List.map_tail, List.mem_map]
  simp only [anyJoin, gather_eq]
  constructor
  · intro env
    rw [holds_fact M _ _ _ (by rw [km, k]; decide), hP]
    constructor
    · rintro ⟨e', he, a⟩
      obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 (mem_of_distinct he)
      obtain ⟨h1, h2⟩ := ((each x hx).1 env).1 ⟨e', he, a⟩
      exact ⟨h1, x.den, (o_mem _).2 ⟨x, hx, rfl⟩, h2⟩
    · rintro ⟨a, p, hp, h⟩
      obtain ⟨x, hx, rfl⟩ := (o_mem _).1 hp
      obtain ⟨e', he, a'⟩ := ((each x hx).1 env).2 ⟨a, h⟩
      obtain ⟨y, hy, ey⟩ := distinct_has (List.mem_flatMap (f := fun x => ask [.ofList (x :: leg.items.tail)] e) |>.2 ⟨x, hx, he⟩)
      exact ⟨y, hy, (agrees_congr ey).2 a'⟩
  · intro e' he
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 (mem_of_distinct he)
    exact (each x hx).2 e' he

theorem mem_begun {hs ts : List Ob} {e t : Ob} :
    t ∈ gather (fun (h, t) => if isKnown e t then [h] else []) (zip hs ts) ↔ ∃ p ∈ hs.zip ts, isKnown e p.2 = true ∧ t = p.1 := by
  simp only [gather_eq, zip_eq, List.mem_flatMap]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  by_cases h : isKnown e p.2 = true <;> simp [h]

theorem rule_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) (again : Solves M ask able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "rule") (f : ruleFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (ruleJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables leg.items.tail) q) := by
  simp only [ruleFits, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨g, gh⟩, len⟩, f⟩ := f
  split at f
  case h_2 => simp at f
  rename_i after ab
  have g := all_good g
  have gh := all_good gh
  have km := keeps.kind (leg.part 1)
  rw [leg_den leg (by rw [k]; decide)]
  have o_den := keeps.look (leg.part 1)
  have hP := pop.rule (leg.part 1) k _ _ ab
  generalize ho : w.look (leg.part 1) = o at *
  have heads : ∀ env : Env, (o.den.part 2).items.map (mean env) = (o.part 2).items.map fun t => mean env t.den := by
    intro env; rw [← Ob.den_part, Ob.den_items, List.map_map]; rfl
  have path : ∀ env, (∀ leg ∈ (o.den.part 3).items, Holds M leg env) ↔ ∀ leg ∈ (o.part 3).items, Holds M leg.den env := by
    intro env; rw [← Ob.den_part, Ob.den_items]; exact den_mem
  have none_known : ∀ i, ¬ Has (blank (o.part 4).number) i := by
    intro i; simp only [Has, blank, part_ofList, fill_eq]
    by_cases hi : i = 0 <;> simp [hi, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  have blank_agrees : ∀ env, Agrees (blank (o.part 4).number) env := fun env i _ h => absurd h (none_known i)
  have u := unify_says (o.part 2).items (values leg.items.tail e) (blank (o.part 4).number) gh
  -- a fact that the leg asks for, in values that agree with the way, starts the rule with what is known
  have start : ∀ env, Agrees e env → ∀ env', (o.part 2).items.map (fun t => mean env' t.den) = leg.items.tail.map (fun t => mean env t.den) →
      ∀ p ∈ (o.part 2).items.zip (values leg.items.tail e), p.2.den ≠ .nil → mean env' p.1.den = p.2.den := by
    intro env a env' h p hp n
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [values, each_eq, List.length_zip, List.length_map, Nat.lt_min] at hi
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1, List.getElem?_eq_getElem hi.2, Option.map_some, Option.some.injEq] at this
    simp only [values, each_eq, List.getElem_zip, List.getElem_map] at n ⊢
    rw [this, value_mean a (g _ (List.getElem_mem hi.2)) n]
  simp only [ruleJoin, pick_eq]
  split
  · rename_i hu
    rw [hu] at u
    refine ⟨fun env => ⟨by simp, ?_⟩, by simp⟩
    rintro ⟨a, h⟩
    rw [holds_fact M _ _ _ (by rw [km, k]; decide), List.map_map, hP] at h
    obtain ⟨env', h1, h2⟩ := h
    rw [heads] at h1
    obtain ⟨p, hp, n, ne⟩ := u env' (blank_agrees env')
    exact absurd (start env a env' h1.symm p hp n) ne
  · rename_i s hu
    rw [hu] at u
    -- the same is known at the start as the check assumed
    have al' : Alike s (begun (o.part 2).items leg.items.tail q (blank (o.part 4).number)) := by
      rw [alike_iff]; intro i
      rw [u.2, begun, has_mark]
      · refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨p, hp, n, pa, pn⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
          simp only [values, each_eq, List.length_zip, List.length_map, Nat.lt_min] at hj
          simp only [values, each_eq, List.getElem_zip, List.getElem_map] at n pa pn
          refine ⟨(o.part 2).items[j], mem_begun.2 ⟨((o.part 2).items[j], leg.items.tail[j]), ?_, ?_, rfl⟩, pa, pn⟩
          · rw [List.mem_iff_getElem]; exact ⟨j, by rw [List.length_zip]; exact Nat.lt_min.2 hj, by simp⟩
          · rw [← alike_known al, known_iff]; exact n
        · rintro ⟨t, ht, ta, tn⟩
          obtain ⟨p, hz, kn, rfl⟩ := mem_begun.1 ht
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
          simp only [List.length_zip, Nat.lt_min] at hj
          simp only [List.getElem_zip] at kn ta tn
          refine ⟨((o.part 2).items[j], value leg.items.tail[j] e), ?_, by rw [← known_iff, alike_known al]; exact kn, ta, tn⟩
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp only [values, each_eq, List.length_zip, List.length_map]; exact Nat.lt_min.2 hj, by simp [values]⟩
      · intro t ht
        obtain ⟨p, hz, -, rfl⟩ := mem_begun.1 ht
        exact ((goodTerm_iff _).1 (gh _ (List.of_mem_zip hz).1)).1
    have sv := again _ _ _ ab s al'
    have kn : ∀ e' ∈ ask (o.part 3).items s, ∀ t ∈ (o.part 2).items, (value t e').den ≠ .nil := by
      intro e' he; exact alike_all (sv.2 e' he) f
    refine join_says g al (by rw [km, k]; decide) ?_ ?_
    · intro v hv
      simp only [project, each_eq] at hv
      obtain ⟨e', he, rfl⟩ := List.mem_map.1 (mem_of_distinct hv)
      have a' : Agrees e' fun i => (e'.part i).den := fun i _ _ => rfl
      obtain ⟨-, h2⟩ := (sv.1 _).1 ⟨e', he, a'⟩
      have vm := values_mean a' gh (kn e' he)
      refine ⟨by simp [values, len], ?_, ?_⟩
      · intro x hx
        simp only [Ob.items_ofList, values, each_eq] at hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact kn e' he t ht
      · rw [Ob.items_ofList, vm, hP]
        exact ⟨_, by rw [heads, List.map_map]; rfl, (path _).2 h2⟩
    · intro env a hp
      obtain ⟨env', h1, h2⟩ := (hP _).1 hp
      rw [heads] at h1
      obtain ⟨e', he, a'⟩ := (sv.1 env').2 ⟨(u.1 env').2 ⟨blank_agrees env', start env a env' h1.symm⟩, (path _).1 h2⟩
      obtain ⟨y, hy, ey⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values (o.part 2).items e)) he)
      refine ⟨y, by simpa [project] using hy, ?_⟩
      rw [← Ob.den_items, ey, Ob.den_items, Ob.items_ofList, values_mean a' gh (kn e' he), h1, List.map_map]
      rfl

/-! ### A count -/

theorem holds_count (M : Meaning) (h r : Obj) (over a b : List Obj) (env : Env) (k : (M.look h).kind = "count") :
    Holds M (.seq [h, r, .seq over, .seq a, .seq b]) env ↔ ∃ l : List (List Obj), l ≠ [] ∧ l.Nodup ∧ mean env r = .atom (toString l.length)
        ∧ ∀ x, x ∈ l ↔ ∃ env', (∀ v ∈ b, mean env' v = mean env v) ∧ (∀ leg ∈ a, Holds M leg env') ∧ x = over.map (mean env') := by
  rw [Holds.eq_def]; simp [k, holdAll_iff]

theorem five {leg : Ob} (n : leg.items.length = 5) (a3 : (leg.part 3).atomic = false) (a4 : (leg.part 4).atomic = false) (a5 : (leg.part 5).atomic = false) :
    leg.den = .seq [(leg.part 1).den, (leg.part 2).den, .seq ((leg.part 3).items.map Ob.den), .seq ((leg.part 4).items.map Ob.den),
      .seq ((leg.part 5).items.map Ob.den)] := by
  match h : leg.items, n with
  | [x, y, z, u, v], _ =>
    have h1 : leg.part 1 = x := by simp [Ob.part, h]
    have h2 : leg.part 2 = y := by simp [Ob.part, h]
    have h3 : leg.part 3 = z := by simp [Ob.part, h]
    have h4 : leg.part 4 = u := by simp [Ob.part, h]
    have h5 : leg.part 5 = v := by simp [Ob.part, h]
    have : leg.atomic = false := by cases leg <;> simp_all [Ob.items, Ob.atomic]
    rw [seq_den this, h, h1, h2, ← seq_den a3, ← seq_den a4, ← seq_den a5, h3, h4, h5]
    rfl

/-- What a way says of some variables, where it says something of them. -/
theorem agrees_known {vs : List Ob} {e : Ob} (hv : ∀ v ∈ vs, isVariable v = true) {env : Env} (a : Agrees e env) {env' : Env}
    (h : ∀ v ∈ vs.map Ob.den, mean env' v = mean env v) : Agrees (only vs e) env' := by
  intro i hi n
  rw [only_part vs e i hv] at n ⊢
  split at n
  · rename_i ex
    rw [ite_eq_left ex]
    obtain ⟨v, hm, rfl⟩ := ex
    have va : v.atomic = true := by have := hv v hm; simp only [isVariable, Bool.and_eq_true] at this; exact this.1
    have := h _ (List.mem_map_of_mem hm)
    rw [mean_den, mean_den, ite_eq_left va, ite_eq_left va] at this
    rw [this]; exact a _ hi n
  · exact absurd rfl n

theorem goods {vs : List Ob} (hv : ∀ v ∈ vs, isVariable v = true) : ∀ t ∈ vs, goodTerm t = true := by
  intro t h; have := hv t h; simp only [isVariable, Bool.and_eq_true] at this; simp [goodTerm, this.1, this.2]

theorem zip_values {ts vs : List Ob} (hl : vs.length = ts.length) (hn : ∀ x ∈ vs, x.den ≠ .nil) (env : Env) :
    (∀ p ∈ ts.zip vs, p.2.den ≠ .nil → mean env p.1.den = p.2.den) ↔ vs.map Ob.den = ts.map fun t => mean env t.den := by
  induction ts generalizing vs with
  | nil => cases vs <;> simp_all
  | cons t ts ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have := ih (vs := vs) (by simpa using hl) (fun x h => hn x (.tail _ h))
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, this, List.map_cons, List.cons.injEq]
      have := hn v (.head _)
      simp [this, eq_comm]

/-- A projection has each row once. -/
theorem project_once (ts ways : List Ob) : ((project ts ways).map fun y => y.items.map Ob.den).Nodup := by
  have h := distinct_once (ways.map fun e => .ofList (values ts e))
  have e : (distinct (ways.map fun e => Ob.ofList (values ts e))).map Ob.den =
      ((distinct (ways.map fun e => Ob.ofList (values ts e))).map fun y => y.items.map Ob.den).map Obj.seq := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (mem_of_distinct hy)
    rw [Ob.den_ofList]; rfl
  rw [e] at h
  exact List.Pairwise.of_map _ (fun a b n h => n (by rw [h])) h

theorem count_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (again : Solves M ask able) {leg e q : Ob}
    (k : (w.look (leg.part 1)).kind = "count") (f : countFits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (countJoin (w.look (leg.part 1)) ask leg w e) e leg.den (mark (variables (leg.part 2 :: (leg.part 5).items)) q) := by
  simp only [countFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq, List.all_eq_true] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨n, a3⟩, a4⟩, a5⟩, gr⟩, hv⟩, ho⟩, f⟩ := f
  split at f
  case h_2 => simp at f
  rename_i after ab
  simp only [Bool.and_eq_true] at f
  obtain ⟨k5, k3⟩ := f
  rw [five n a3 a4 a5]
  simp only [countJoin, pick_eq, keep_eq]
  have s := again _ _ _ ab (only (leg.part 5).items e) (alike_only hv al)
  generalize leg.part 2 = r at *
  generalize (leg.part 3).items = over at *
  generalize (leg.part 4).items = path at *
  generalize (leg.part 5).items = shared at *
  generalize ask path (only shared e) = found at s ⊢
  have gs := goods hv
  have go := goods ho
  have ks : ∀ x ∈ found, ∀ t ∈ shared, (value t x).den ≠ .nil := fun x hx => alike_all (s.2 x hx) k5
  have ko : ∀ x ∈ found, ∀ t ∈ over, (value t x).den ≠ .nil := fun x hx => alike_all (s.2 x hx) k3
  let own : Ob → Env := fun x i => (x.part i).den
  have ao : ∀ x, Agrees x (own x) := fun x i _ _ => rfl
  have holds : ∀ x ∈ found, ∀ leg ∈ path, Holds M leg.den (own x) := fun x hx => ((s.1 _).1 ⟨x, hx, ao x⟩).2
  -- the members of a group, and the values that they have
  have group : ∀ (env : Env) (g : Ob), Agrees e env → g.atomic = false → g.items.map Ob.den = shared.map (fun t => mean env t.den) → ∀ x : List Obj,
      (∃ y ∈ project over (found.filter fun x => Ob.ofList (values shared x) == g), y.items.map Ob.den = x) ↔
      ∃ env', (∀ v ∈ shared.map Ob.den, mean env' v = mean env v) ∧ (∀ leg ∈ path.map Ob.den, Holds M leg env') ∧ x = (over.map Ob.den).map (mean env') := by
    intro env g a ga hg x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [project, each_eq] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_of_distinct hy)
      obtain ⟨hx, e1⟩ := List.mem_filter.1 hx
      refine ⟨own x, ?_, den_mem.2 (holds x hx), by rw [Ob.items_ofList, values_mean (ao x) go (ko x hx)]⟩
      have e1 := (Ob.beq_iff _ _).1 e1
      have := congrArg Obj.items e1
      rw [Ob.den_items, Ob.den_items, Ob.items_ofList, values_mean (ao x) gs (ks x hx), hg, List.map_map] at this
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact List.map_inj_left.1 this u hu
    · rintro ⟨env', h1, h2, rfl⟩
      obtain ⟨x, hx, ax⟩ := (s.1 env').2 ⟨agrees_known hv a h1, den_mem.1 h2⟩
      have e1 : (Ob.ofList (values shared x) == g) = true := by
        rw [Ob.beq_iff, seq_den ga, hg, Ob.den_ofList, values_mean ax gs (ks x hx), List.map_map]
        congr 1
        exact List.map_congr_left fun u hu => h1 _ (List.mem_map_of_mem hu)
      obtain ⟨y, hy, ey⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values over e)) (List.mem_filter (p := fun x => Ob.ofList (values shared x) == g) |>.2 ⟨hx, e1⟩))
      refine ⟨y, by simpa [project] using hy, ?_⟩
      rw [← Ob.den_items, ey, Ob.den_items, Ob.items_ofList, values_mean ax go (ko x hx)]
  -- each group is of the values that some way has
  have groups : ∀ g ∈ project shared found, ∃ x ∈ found, g = Ob.ofList (values shared x) := by
    intro g hg
    simp only [project, each_eq] at hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_of_distinct hg)
    exact ⟨x, hx, rfl⟩
  have gfull : ∀ x ∈ found, ∀ v ∈ values shared x, v.den ≠ .nil := by
    intro x hx v hv
    simp only [values, each_eq] at hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact ks x hx t ht
  -- one group, joined with the way
  have one : ∀ x ∈ found, ∀ env, (∃ e', bind (unify (some e) shared (values shared x)) r
        (.ofNat (project over (found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x))).length) = some e' ∧ Agrees e' env) ↔
      Agrees e env ∧ (values shared x).map Ob.den = shared.map (fun t => mean env t.den) ∧
        mean env r.den = .atom (toString (project over (found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x))).length) := by
    intro x hx env
    generalize (project over (found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x))).length = c
    have u := unify_says shared (values shared x) e gs
    have z := zip_values (ts := shared) (by simp [values]) (gfull x hx) env
    cases hu : unify (some e) shared (values shared x) with
    | none =>
      rw [hu] at u
      simp only [bind, reduceCtorEq, false_and, exists_false, false_iff]
      rintro ⟨a, h, -⟩
      obtain ⟨p, hp, n, ne⟩ := u env a
      exact ne (z.2 h p hp n)
    | some e1 =>
      rw [hu] at u
      have b := bind_says e1 r (.ofNat c) gr
      simp only [Ob.den_ofNat, ne_eq, reduceCtorEq, not_false_eq_true, true_implies, true_and] at b
      cases hb : bind (some e1) r (.ofNat c) with
      | none =>
        rw [hb] at b
        simp only [reduceCtorEq, false_and, exists_false, false_iff]
        rintro ⟨a, h, h'⟩
        exact b env ((u.1 env).2 ⟨a, z.2 h⟩) h'
      | some e2 =>
        rw [hb] at b
        simp only [Option.some.injEq, exists_eq_left']
        rw [b.1, u.1, z, and_assoc]
  constructor
  · intro env
    rw [holds_count M _ _ _ _ _ _ (by rw [keeps.kind, k])]
    constructor
    · rintro ⟨e', he, a⟩
      obtain ⟨g, hg, he⟩ := List.mem_filterMap.1 he
      obtain ⟨x, hx, rfl⟩ := groups g hg
      obtain ⟨a1, h1, h2⟩ := (one x hx env).1 ⟨e', he, a⟩
      have gm := group env (.ofList (values shared x)) a1 rfl h1
      refine ⟨a1, (project over (found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x))).map fun y => y.items.map Ob.den, ?_, ?_, ?_, ?_⟩
      · intro n
        rw [List.map_eq_nil_iff] at n
        have : x ∈ found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x) :=
          List.mem_filter.2 ⟨hx, (Ob.beq_iff _ _).2 rfl⟩
        obtain ⟨y, hy, -⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values over e)) this)
        simp only [project, each_eq] at n
        rw [n] at hy
        simp at hy
      · exact project_once _ _
      · rw [h2, List.length_map]
      · intro x; rw [List.mem_map]; exact gm x
    · rintro ⟨a, l, l1, l2, l3, l4⟩
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil l l1
      obtain ⟨env', h1, h2, -⟩ := (l4 t).1 ht
      obtain ⟨x, hx, ax⟩ := (s.1 env').2 ⟨agrees_known hv a h1, den_mem.1 h2⟩
      obtain ⟨g, hg, eg⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values shared e)) hx)
      have hg' : g ∈ project shared found := by simpa [project] using hg
      obtain ⟨y, hy, rfl⟩ := groups g hg'
      have hs : (values shared y).map Ob.den = shared.map (fun t => mean env t.den) := by
        have := congrArg Obj.items eg
        rw [Ob.den_items, Ob.den_items, Ob.items_ofList, Ob.items_ofList, values_mean ax gs (ks x hx), List.map_map] at this
        rw [this]
        exact List.map_congr_left fun u hu => h1 _ (List.mem_map_of_mem hu)
      have gm := group env (.ofList (values shared y)) a rfl hs
      have len : l.length = (project over (found.filter fun z => Ob.ofList (values shared z) == .ofList (values shared y))).length := by
        have := (List.perm_ext_iff_of_nodup l2 (project_once over (found.filter fun z => Ob.ofList (values shared z) == .ofList (values shared y)))).2 (by
          intro x; rw [l4, ← gm x, List.mem_map])
        rw [this.length_eq, List.length_map]
      obtain ⟨e', he, a'⟩ := (one y hy env).2 ⟨a, hs, by rw [l3, len]⟩
      exact ⟨e', List.mem_filterMap.2 ⟨_, hg', he⟩, a'⟩
  · intro e' he
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.1 he
    obtain ⟨x, hx, rfl⟩ := groups g hg
    rw [Ob.items_ofList] at he
    have u := unify_says shared (values shared x) e gs
    cases hu : unify (some e) shared (values shared x) with
    | none => rw [hu] at he; simp [bind] at he
    | some e1 =>
      rw [hu] at u he
      have b := bind_says e1 r (.ofNat (project over (found.filter fun y => Ob.ofList (values shared y) == .ofList (values shared x))).length) gr
      rw [he] at b
      rw [alike_iff]; intro i
      rw [b.2, u.2, has_mark _ _ (by
        intro u hu ua
        obtain ⟨u', hu', ua', e'⟩ := (mem_variables _ u.number).1 ⟨u, hu, ua, rfl⟩
        rw [← e']
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact ((goodTerm_iff _).1 gr).1 ua'
        · exact ((goodTerm_iff _).1 (gs _ hu')).1 ua'), mem_variables, ← alike_iff.1 al i, or_assoc]
      refine or_congr_right ?_
      simp only [Ob.den_ofNat, ne_eq, reduceCtorEq, not_false_eq_true, true_and, List.mem_cons, exists_eq_or_imp]
      rw [or_comm]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨p, hp, -, h⟩; exact ⟨p.1, (List.of_mem_zip hp).1, h⟩
      · rintro ⟨t, ht, h⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
        have hj' : j < (values shared x).length := by simpa [values] using hj
        refine ⟨(shared[j], (values shared x)[j]), ?_, gfull x hx _ (List.getElem_mem hj'), h⟩
        rw [List.mem_iff_getElem]
        exact ⟨j, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hj, hj'⟩, by simp⟩

/-! ### Every kind, and the path -/

variable (o : Ob) (ask : Ask) (able : Able) (leg e : Ob)

theorem join_kind (w : World) : join o ask leg w e =
    if o.kind = "fact" then factJoin o ask leg w e else if o.kind = "rule" then ruleJoin o ask leg w e
    else if o.kind = "any" then anyJoin o ask leg w e else if o.kind = "type" then typeJoin o ask leg w e
    else if o.kind = "none" then noneJoin o ask leg w e else if o.kind = "other" then otherJoin o ask leg w e
    else if o.kind = "precedes" then lessJoin o ask leg w e
    else if o.kind = "count" then countJoin o ask leg w e else [] := by
  simp [join, join.other, Text.same]
theorem fits_kind : fits o able leg e =
    if o.kind = "fact" then factFits o able leg e else if o.kind = "rule" then ruleFits o able leg e
    else if o.kind = "any" then anyFits o able leg e else if o.kind = "type" then typeFits o able leg e
    else if o.kind = "none" then noneFits o able leg e else if o.kind = "other" then otherFits o able leg e
    else if o.kind = "precedes" then lessFits o able leg e
    else if o.kind = "count" then countFits o able leg e else false := by
  simp [fits, fits.other, Text.same]
theorem speaks_kind : speaks o leg =
    if o.kind = "none" then variables (leg.part 3).items else if o.kind = "other" then variables ((leg.part 2).items ++ (leg.part 3).items)
    else if o.kind = "count" then variables (leg.part 2 :: (leg.part 5).items) else variables leg.items.tail := by
  simp [speaks, speaks.other, Text.same, noneVars, otherVars, countVars, ownVars]

/-- One leg of any kind, where it can be worked out. -/
theorem leg_gives (keeps : Keeps w M) {ask : Ask} {able : Able} (pop : Populated w M able) (again : Solves M ask able) (single : Single M able)
    {leg e q : Ob} (f : fits (w.look (leg.part 1)) able leg q = true) (al : Alike e q) :
    Gives M (join (w.look (leg.part 1)) ask leg w e) e leg.den (mark (speaks (w.look (leg.part 1)) leg) q) := by
  rw [fits_kind] at f
  rw [join_kind, speaks_kind]
  by_cases h1 : (w.look (leg.part 1)).kind = "fact"
  · simp only [h1, ite_true] at f; simpa [h1] using fact_gives keeps pop h1 f al
  by_cases h2 : (w.look (leg.part 1)).kind = "rule"
  · simp [h2] at f; simpa [h2] using rule_gives keeps pop again h2 f al
  by_cases h3 : (w.look (leg.part 1)).kind = "any"
  · simp [h3] at f; simpa [h3] using any_gives keeps pop again single h3 f al
  by_cases h4 : (w.look (leg.part 1)).kind = "type"
  · simp [h4] at f; simpa [h4] using type_gives keeps pop h4 f al
  by_cases h5 : (w.look (leg.part 1)).kind = "none"
  · simp [h5] at f; simpa [h5] using none_gives keeps again h5 f al
  by_cases h6 : (w.look (leg.part 1)).kind = "other"
  · simp [h6] at f; simpa [h6] using other_gives keeps h6 f al
  by_cases h7 : (w.look (leg.part 1)).kind = "count"
  · simp [h7] at f; simpa [h7] using count_gives keeps again h7 f al
  by_cases h8 : (w.look (leg.part 1)).kind = "precedes"
  · simp [h8] at f; simpa [h8] using less_gives keeps pop h8 f al
  · simp [h1, h2, h3, h4, h5, h6, h7, h8] at f

/-! ### The order of the legs -/

theorem alike_knownFun {e q : Ob} (al : Alike e q) : isKnown e = isKnown q := funext (alike_known al)
theorem ready_alike (o leg : Ob) {e q : Ob} (al : Alike e q) : ready o leg e = ready o leg q := by
  simp only [ready, ready.other, noneReady, otherReady, lessReady, allKnown, alike_knownFun al]
theorem cost_alike (o leg : Ob) {e q : Ob} (al : Alike e q) : cost o leg e = cost o leg q := by
  have h1 : ∀ ts, openIn ts e = openIn ts q := by intro ts; simp only [openIn, alike_knownFun al]
  have h2 : readCost o leg e = readCost o leg q := by simp only [readCost, h1]
  have h3 : countCost o leg e = countCost o leg q := by rw [countCost, countCost, allKnown, allKnown, alike_knownFun al]
  simp only [cost, cost.other, ruleCost, noneCost, h2, h3]
theorem pickLeg_alike (w : World) (path : List Ob) {e q : Ob} (al : Alike e q) : pickLeg w e path = pickLeg w q path := by
  induction path with
  | nil => rfl
  | cons leg legs ih => simp only [pickLeg, ih, ready_alike _ _ al, cost_alike _ _ al]

theorem mark_alike (ts : List Ob) {e q : Ob} (g : ∀ t ∈ ts, t.atomic = true → t.number ≠ 0) (al : Alike e q) : Alike (mark ts e) (mark ts q) := by
  rw [alike_iff] at *; intro i; rw [has_mark _ _ g, has_mark _ _ g, al i]

theorem pickLeg_perm (w : World) (e : Ob) (path : List Ob) {c : Nat} {leg : Ob} {rest : List Ob} (h : pickLeg w e path = some (c, leg, rest)) :
    (leg :: rest).Perm path := by
  induction path generalizing c leg rest with
  | nil => simp [pickLeg] at h
  | cons l ls ih =>
    simp only [pickLeg] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h; exact .refl _
      · simp at h
    · rename_i d best rest' h'
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h; exact .refl _
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (List.Perm.swap _ _ _).trans ((ih h').cons l)

theorem plan_perm (w : World) (k : Nat) (path : List Ob) (e : Ob) : (plan w k path e).Perm path := by
  induction k generalizing path e with
  | zero => exact .refl _
  | succ k ih =>
    simp only [plan]
    split
    · exact .refl _
    · split
      · exact .refl _
      · rename_i h; exact ((ih _ _).cons _).trans (pickLeg_perm w e path h)

theorem plan_alike (w : World) (k : Nat) (path : List Ob) {e q : Ob} (al : Alike e q)
    (g : ∀ leg ∈ path, ∀ t ∈ speaks (w.look (leg.part 1)) leg, t.atomic = true → t.number ≠ 0) : plan w k path e = plan w k path q := by
  induction k generalizing path e q with
  | zero => rfl
  | succ k ih =>
    simp only [plan, pickLeg_alike w path al]
    split
    · rfl
    cases h : pickLeg w q path with
    | none => rfl
    | some x =>
      obtain ⟨c, leg, rest⟩ := x
      have p := pickLeg_perm w q path h
      simp only
      rw [ih rest (mark_alike _ (g leg (p.mem_iff.1 (.head _))) al) fun l hl => g l (p.mem_iff.1 (.tail _ hl))]

/-- What a leg speaks of is variables, where it can be worked out. -/
theorem speaks_good {o leg q : Ob} {able : Able} (f : fits o able leg q = true) : ∀ t ∈ speaks o leg, t.atomic = true → t.number ≠ 0 := by
  have good : ∀ ts : List Ob, (∀ t ∈ ts, goodTerm t = true) → ∀ t ∈ variables ts, t.atomic = true → t.number ≠ 0 := by
    intro ts g t ht
    exact ((goodTerm_iff t).1 (g t (List.mem_filter.1 (by simpa [variables] using mem_of_distinct ht)).1)).1
  rw [fits_kind] at f
  rw [speaks_kind]
  by_cases h1 : o.kind = "fact"
  · simp [h1] at f ⊢; simp only [factFits, Bool.and_eq_true] at f; exact good _ (all_good f.1)
  by_cases h2 : o.kind = "rule"
  · simp [h2] at f ⊢; simp only [ruleFits, Bool.and_eq_true] at f; exact good _ (all_good f.1.1.1)
  by_cases h3 : o.kind = "any"
  · simp [h3] at f ⊢; simp only [anyFits, Bool.and_eq_true] at f; exact good _ (all_good f.1)
  by_cases h4 : o.kind = "type"
  · simp [h4] at f ⊢; simp only [typeFits, Bool.and_eq_true] at f; exact good _ (all_good f.1)
  by_cases h5 : o.kind = "none"
  · simp [h5] at f ⊢; simp only [noneFits, Bool.and_eq_true, all_eq, List.all_eq_true] at f; exact good _ (goods f.1.1.2)
  by_cases h6 : o.kind = "other"
  · simp [h6] at f ⊢; simp only [otherFits, Bool.and_eq_true] at f
    exact good _ fun t ht => (List.mem_append.1 ht).elim (all_good f.1.1.2 t) (all_good f.1.2 t)
  by_cases h7 : o.kind = "count"
  · simp [h7] at f ⊢; simp only [countFits, Bool.and_eq_true, all_eq, List.all_eq_true] at f
    exact good _ fun t ht => (List.mem_cons.1 ht).elim (fun e => e ▸ f.1.1.1.2) (goods f.1.1.2 t)
  by_cases h8 : o.kind = "precedes"
  · simp [h8] at f ⊢; simp only [lessFits, Bool.and_eq_true] at f; exact good _ (all_good f.1.1)
  · simp [h1, h2, h3, h4, h5, h6, h7, h8] at f

/-- The check, one leg after another. -/
def ableStep (w : World) (able : Able) (e : Option Ob) (leg : Ob) : Option Ob := match e with
  | none => none
  | some e => if fits (w.look (leg.part 1)) able leg e then some (mark (speaks (w.look (leg.part 1)) leg) e) else none
theorem ableTo_eq (w : World) (deep : Nat) (path : List Ob) (e : Ob) :
    ableTo w (deep + 1) path e = (plan w path.length path e).foldl (ableStep w (ableTo w deep)) (some e) := by
  rw [ableTo, fold_eq]; rfl
theorem solve_eq (w : World) (deep : Nat) (path : List Ob) (e : Ob) :
    solve w (deep + 1) path e = (plan w path.length path e).foldl (fun ways leg => ways.flatMap (join (w.look (leg.part 1)) (solve w deep) leg w)) [e] := by
  rw [solve, fold_eq]; simp only [gather_eq]; rfl

theorem ableStep_none (w : World) (able : Able) (legs : List Ob) : legs.foldl (ableStep w able) none = none := by
  induction legs with
  | nil => rfl
  | cons l ls ih => simpa [ableStep] using ih

theorem able_legs (w : World) (able : Able) (legs : List Ob) (q after : Ob) (h : legs.foldl (ableStep w able) (some q) = some after) :
    ∀ leg ∈ legs, ∃ q, fits (w.look (leg.part 1)) able leg q = true := by
  induction legs generalizing q with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldl_cons, ableStep] at h
    split at h
    · rename_i f
      intro leg hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨q, f⟩
      · exact ih _ h leg hl
    · rw [ableStep_none] at h; simp at h

theorem single_able (kind : ∀ h : Ob, (M.look h.den).kind = (w.look h).kind) (deep : Nat) : Single M (ableTo w deep) := by
  intro x ts q after g h
  cases deep with
  | zero => simp [ableTo] at h
  | succ deep =>
    have p : plan w [Ob.ofList (x :: ts)].length [Ob.ofList (x :: ts)] q = [Ob.ofList (x :: ts)] := List.perm_singleton.1 (plan_perm _ _ _ _)
    rw [ableTo_eq, p, List.foldl_cons, List.foldl_nil, ableStep] at h
    split at h
    case isFalse => simp at h
    rename_i f
    have p1 : (Ob.ofList (x :: ts)).part 1 = x := rfl
    have ti : (Ob.ofList (x :: ts)).items.tail = ts := rfl
    rw [p1] at f h
    have g := all_good g
    have li : (Ob.ofList (x :: ts)).items = x :: ts := rfl
    -- a constant is no list of variables, and a variable no list
    have bad : ∀ t : Ob, goodTerm t = true → t.atomic = false → ∀ P : Ob → Prop, (∀ c ∈ t.items, P c) → ∃ c, c.den = .atom "CONST" ∧ P c := by
      intro t gt ta P hP
      have c1 := ((goodTerm_iff t).1 gt).2 ta
      refine ⟨t.part 1, c1.1, hP _ ?_⟩
      cases hi : t.items with
      | nil => simp [Ob.part, hi] at c1
      | cons a b => simp [Ob.part, hi]
    have novar : ∀ c : Ob, c.den = .atom "CONST" → isVariable c = false ∧ goodTerm c = false := by
      intro c hc
      have ca := ((Ob.den_atom_iff _ _).1 hc).1
      have cn : c.number = 0 := by rw [← Ob.den_number, hc, constant_number]
      simp [isVariable, goodTerm, ca, cn]
    have kinds : (w.look x).kind ≠ "none" ∧ (w.look x).kind ≠ "other" ∧ (w.look x).kind ≠ "count" := by
      rw [fits_kind] at f
      have at' : ∀ i, i < ts.length → goodTerm ((Ob.ofList (x :: ts)).part (i + 2)) = true := by
        intro i hi
        have : (Ob.ofList (x :: ts)).part (i + 2) = ts[i] := by simp [Ob.part, li, List.getD_eq_getElem?_getD, hi]
        rw [this]; exact g _ (List.getElem_mem hi)
      refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
      · simp [h5] at f
        simp only [noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq, List.all_eq_true, li, List.length_cons] at f
        obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, hv⟩, -⟩, -⟩ := f
        obtain ⟨c, hc, h⟩ := bad _ (at' 1 (by omega)) a3 _ hv
        rw [(novar c hc).1] at h; simp at h
      · simp [h6] at f
        simp only [otherFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', li, List.length_cons] at f
        obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, g2⟩, -⟩, -⟩ := f
        obtain ⟨c, hc, h⟩ := bad _ (at' 0 (by omega)) a2 _ (all_good g2)
        rw [(novar c hc).2] at h; simp at h
      · simp [h7] at f
        simp only [countFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq, List.all_eq_true, li, List.length_cons] at f
        obtain ⟨⟨⟨⟨⟨⟨⟨n, a3⟩, -⟩, -⟩, -⟩, -⟩, hv⟩, -⟩ := f
        obtain ⟨c, hc, h⟩ := bad _ (at' 1 (by omega)) a3 _ hv
        rw [(novar c hc).1] at h; simp at h
    refine ⟨by rw [kind]; exact kinds, ?_⟩
    rw [speaks_kind, ite_eq_right kinds.1, ite_eq_right kinds.2.1, ite_eq_right kinds.2.2, ti] at h
    exact (Option.some.inj h).symm

/-- **The ways that a path gives are just those in which all of its legs hold.** -/
theorem solve_says (keeps : Keeps w M) (pop : ∀ deep, Populated w M (ableTo w deep)) (deep : Nat) : Solves M (solve w deep) (ableTo w deep) := by
  induction deep with
  | zero => intro path q after h; simp [ableTo] at h
  | succ deep ih =>
    intro path q after h e al
    rw [ableTo_eq] at h
    rw [solve_eq]
    have pq := plan_perm w path.length path q
    have legs := able_legs _ _ _ _ _ h
    rw [plan_alike w path.length path al fun leg hl => by
      obtain ⟨q, f⟩ := legs leg (pq.mem_iff.2 hl); exact speaks_good f]
    have perm : ∀ env, (∀ leg ∈ path, Holds M leg.den env) ↔ ∀ leg ∈ plan w path.length path q, Holds M leg.den env := by
      intro env; simp only [pq.mem_iff]
    simp only [perm]
    generalize plan w path.length path q = order at h
    clear legs pq perm
    -- each leg joins what the legs before it gave
    suffices main : ∀ (ways : List Ob) (S : Env → Prop), (∀ env, (∃ e' ∈ ways, Agrees e' env) ↔ S env) → (∀ e' ∈ ways, Alike e' q) →
        (∀ env, (∃ e' ∈ order.foldl (fun ways leg => ways.flatMap (join (w.look (leg.part 1)) (solve w deep) leg w)) ways, Agrees e' env) ↔
          S env ∧ ∀ leg ∈ order, Holds M leg.den env) ∧
        ∀ e' ∈ order.foldl (fun ways leg => ways.flatMap (join (w.look (leg.part 1)) (solve w deep) leg w)) ways, Alike e' after by
      exact main [e] (Agrees e) (by simp) (by simpa using al)
    clear al
    induction order generalizing q with
    | nil =>
      intro ways S h1 h2
      obtain rfl : q = after := by simpa using h
      exact ⟨by simpa using h1, h2⟩
    | cons leg order ih2 =>
      intro ways S h1 h2
      rw [List.foldl_cons, ableStep] at h
      split at h
      case isFalse => rw [ableStep_none] at h; simp at h
      rename_i f
      have gives : ∀ e' ∈ ways, Gives M (join (w.look (leg.part 1)) (solve w deep) leg w e') e' leg.den (mark (speaks (w.look (leg.part 1)) leg) q) :=
        fun e' he => leg_gives keeps (pop deep) ih (single_able keeps.kind deep) f (h2 e' he)
      have next := ih2 _ h (ways.flatMap (join (w.look (leg.part 1)) (solve w deep) leg w)) (fun env => S env ∧ Holds M leg.den env)
        (by
          intro env
          rw [← h1]
          constructor
          · rintro ⟨x, hx, a⟩
            obtain ⟨e', he, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨a1, a2⟩ := ((gives e' he).1 env).1 ⟨x, hx, a⟩
            exact ⟨⟨e', he, a1⟩, a2⟩
          · rintro ⟨⟨e', he, a1⟩, a2⟩
            obtain ⟨x, hx, a⟩ := ((gives e' he).1 env).2 ⟨a1, a2⟩
            exact ⟨x, List.mem_flatMap.2 ⟨e', he, hx⟩, a⟩)
        (by
          intro x hx
          obtain ⟨e', he, hx⟩ := List.mem_flatMap.1 hx
          exact (gives e' he).2 x hx)
      refine ⟨fun env => ?_, next.2⟩
      rw [List.foldl_cons, next.1, and_assoc]
      simp only [List.mem_cons, forall_eq_or_imp]

end Ast
