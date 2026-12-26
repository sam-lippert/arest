import Ast.Says.Kinds
/-! The facts of a name, and what a path, or several, say of it: a rule is a path as a fact type, and what is given by several has the facts of each. -/
namespace Ast
open Sq

variable {w : World}

/-! ### What the check of a path says of each leg of it -/

/-- A path that can be worked out where something is known before it. -/
def Reads (w : World) (path : List Ob) : Prop := ∃ deep q after, ableTo deep w path q = some after
/-- A leg that is one of such a path. -/
def Fit (w : World) (leg : Ob) : Prop := ∃ deep q, fits (w.look (leg.part 1)) w (ableTo deep) leg q = true

theorem Works.reads {path : List Ob} {n : Nat} (h : Works w path n) : Reads w path := by
  obtain ⟨deep, -, after, able⟩ := h; exact ⟨deep, _, after, able⟩
theorem Reads.fit {path : List Ob} (h : Reads w path) : ∀ leg ∈ path, Fit w leg := by
  obtain ⟨deep, q, after, able⟩ := h
  cases deep with
  | zero => simp [ableTo] at able
  | succ deep => exact fun leg hl => let ⟨q, f⟩ := able_mem able leg hl; ⟨deep, q, f⟩
theorem Fit.kind {leg : Ob} (h : Fit w leg) : (w.look (leg.part 1)).kind ≠ "" := by
  obtain ⟨deep, q, f⟩ := h
  intro e; rw [fits_kind] at f; simp [e] at f
theorem Fit.den {leg : Ob} (h : Fit w leg) : leg.den = .seq ((leg.part 1).den :: leg.items.tail.map Ob.den) := leg_den leg h.kind
theorem Fit.rule {leg : Ob} (h : Fit w leg) (k : (w.look (leg.part 1)).kind = "rule") :
    Reads w ((w.look (leg.part 1)).part 3).items ∧ leg.items.tail.length = ((w.look (leg.part 1)).part 2).items.length := by
  obtain ⟨deep, q, f⟩ := h
  rw [fits_kind] at f
  simp only [k, String.reduceEq, ite_true, ite_false, ruleFits, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨-, len⟩, f⟩ := f
  split at f
  · rename_i after able; exact ⟨⟨deep, _, after, able⟩, len⟩
  · simp at f
theorem Fit.any {leg : Ob} (h : Fit w leg) (k : (w.look (leg.part 1)).kind = "any") :
    ∀ x ∈ (w.look (leg.part 1)).items.tail, Fit w (.ofList (x :: leg.items.tail)) := by
  obtain ⟨deep, q, f⟩ := h
  rw [fits_kind] at f
  simp only [k, String.reduceEq, ite_true, ite_false, anyFits, Bool.and_eq_true, all_eq, List.all_eq_true, Option.isSome_iff_exists] at f
  intro x hx
  obtain ⟨after, able⟩ := f.2 x hx
  exact Reads.fit ⟨deep, q, after, able⟩ _ (.head _)
/-- What is said of the absence of a path. -/
theorem Fit.none {leg : Ob} (h : Fit w leg) (k : (w.look (leg.part 1)).kind = "none") :
    leg.den = .seq [(leg.part 1).den, .seq ((leg.part 2).items.map Ob.den), .seq ((leg.part 3).items.map Ob.den)] ∧
      (∀ v ∈ (leg.part 3).items, isVariable v = true) ∧ Reads w (leg.part 2).items := by
  obtain ⟨deep, q, f⟩ := h
  rw [fits_kind] at f
  simp only [k, String.reduceEq, ite_true, ite_false, noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq, List.all_eq_true, Option.isSome_iff_exists] at f
  obtain ⟨⟨⟨⟨⟨l3, a2⟩, a3⟩, hv⟩, -⟩, after, able⟩ := f
  exact ⟨three l3 a2 a3, hv, deep, _, after, able⟩

/-- **A path as a fact type of its own has just the facts of its definition**: those for which some values make the head and every leg of it hold. -/
theorem path_says (plain : Plain w) (h : Ob) (k : (w.look h).kind = "rule") (work : Reads w ((w.look h).part 3).items) (xs : List Obj) :
    w.meaning.P h.den xs ↔ RuleSays w.meaning (w.look h).den xs := by
  obtain ⟨deep, q, after, ab⟩ := work
  exact (meaning_populated w plain deep).rule h k q after ab xs
theorem ruleSays_iff (M : Meaning) (o : Ob) (xs : List Obj) :
    RuleSays M o.den xs ↔ ∃ env, xs = (o.part 2).items.map (fun t => mean env t.den) ∧ ∀ leg ∈ (o.part 3).items, Holds M leg.den env := by
  refine exists_congr fun env => ?_
  rw [← Ob.den_part, ← Ob.den_part, Ob.den_items, Ob.den_items, List.map_map, den_mem]
  rfl

/-- An object that is no atom stands for itself. -/
theorem look_list {x : Ob} (h : x.atomic = false) : w.look x = x := by unfold World.look; rw [h]; rfl
theorem kind_list {x : Ob} (k : x.kind ≠ "") : x.atomic = false := by
  cases h : x.atomic with
  | false => rfl
  | true => cases x <;> first | exact absurd rfl k | cases h

/-- What gives the facts of a name that has them by paths: the one that it stands for, or each of several. -/
theorem sources_says (plain : Plain w) {leg : Ob} (f : Fit w leg) (k : (w.look (leg.part 1)).kind = "any" ∨ (w.look (leg.part 1)).kind = "rule") (env : Env) :
    (w.meaning.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env)) ↔
      ∃ y ∈ sources (w.look (leg.part 1)), w.meaning.P y.den ((leg.items.tail.map Ob.den).map (mean env))) ∧
    ∀ y ∈ sources (w.look (leg.part 1)), y.kind = "rule" → Reads w (y.part 3).items := by
  have src : sources (w.look (leg.part 1)) = if (w.look (leg.part 1)).kind = "any" then (w.look (leg.part 1)).items.tail else
      if (w.look (leg.part 1)).kind = "least" then drop 3 (w.look (leg.part 1)).items else [w.look (leg.part 1)] := by
    simp only [sources, sources.other, Text.same, anySources, leastSources, beq_iff_eq]
  rw [src]
  rcases k with k | k
  · rw [ite_eq_left k]
    refine ⟨?_, fun y hy ky => ?_⟩
    · obtain ⟨deep, q, fit⟩ := f
      rw [fits_kind] at fit
      simp only [k, String.reduceEq, ite_true, ite_false, anyFits, Bool.and_eq_true, all_eq, List.all_eq_true, Option.isSome_iff_exists] at fit
      rw [(meaning_populated w plain deep).any _ k _ q fit.1 fit.2 env, AnySays]
      constructor
      · rintro ⟨x, hx, h⟩
        rw [Ob.den_items, ← List.map_tail, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, h⟩
      · rintro ⟨x, hx, h⟩; exact ⟨x.den, by rw [Ob.den_items, ← List.map_tail]; exact List.mem_map_of_mem hx, h⟩
    · have own : w.look y = y := look_list (kind_list (by rw [ky]; decide))
      have fy := f.any k y hy
      have p1 : (Ob.ofList (y :: leg.items.tail)).part 1 = y := rfl
      have := (fy.rule (by rw [p1, own, ky])).1
      rwa [p1, own] at this
  · rw [ite_eq_right (by rw [k]; decide), ite_eq_right (by rw [k]; decide)]
    have own : w.look (w.look (leg.part 1)) = w.look (leg.part 1) := look_list (kind_list (by rw [k]; decide))
    have work := (f.rule k).1
    simp only [List.mem_singleton, exists_eq_left, forall_eq]
    refine ⟨?_, fun _ => work⟩
    rw [path_says plain _ k work, path_says plain _ (by rw [own, k]) (by rw [own]; exact work), own]

/-- What stands as one of the paths that give the facts of a name says which kind of object the name has. -/
theorem kind_sources {o y : Ob} (h : y ∈ sources o) (k : y.kind = "rule") (l : o.kind ≠ "least") : o.kind = "any" ∨ o.kind = "rule" := by
  have src : sources o = if o.kind = "any" then o.items.tail else if o.kind = "least" then drop 3 o.items else [o] := by
    simp only [sources, sources.other, Text.same, anySources, leastSources, beq_iff_eq]
  rw [src] at h
  split at h
  · exact .inl ‹_›
  · rw [List.mem_singleton] at h; subst h; exact .inr k

/-! ### Asking a name for its facts -/

theorem numbers_eq (vs : List Ob) : each (fun (i, _) => Ob.ofNat i) (numbered vs) = upTo vs.length := by
  apply List.ext_getElem?
  intro i
  simp only [upTo_get, each_eq, numbered, countFrom_eq, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; simp [Nat.add_comm]
  · rename_i h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem good_upTo (n : Nat) : goodTerms (upTo n) = true := by
  simp only [goodTerms, all_eq, List.all_eq_true]
  intro v hv
  obtain ⟨i, h1, -, rfl⟩ := (mem_upTo n v).1 hv
  simp only [goodTerm, show (Ob.ofNat i).atomic = true from rfl, ite_true, number_ofNat, bne_iff_ne, ne_eq]; omega

variable {f : Ob} {vs : List Ob} {q after : Ob} {deep : Nat}

/-- The ways of asking a name for its facts have a value in every role. -/
theorem facts_known (made : w.Sane) (able : ableTo deep w [.ofList (f :: upTo vs.length)] q = some after) (enough : deep ≤ 1000000000) (al : Alike (.ofList vs) q) :
    ∀ e' ∈ w.ask [.ofList (f :: upTo vs.length)] (.ofList vs), ∀ t ∈ upTo vs.length, (value t e').den ≠ .nil := by
  have s := ask_says made able enough al
  obtain ⟨-, rfl⟩ := single_able (M := w.meaning) meaning_kind deep _ _ _ _ (good_upTo _) able
  have g := all_good (good_upTo vs.length)
  intro e' he t ht
  have al := alike_iff.1 (s.2 e' he) t.number
  rw [has_mark _ _ (fun u hu ua => by
    obtain ⟨u', hu', ua', e'⟩ := (mem_variables _ u.number).1 ⟨u, hu, ua, rfl⟩
    rw [← e']; exact ((goodTerm_iff u').1 (g u' hu')).1 ua'), mem_variables] at al
  have ta : t.atomic = true := by obtain ⟨i, -, -, rfl⟩ := (mem_upTo _ t).1 ht; rfl
  rw [value_part, ite_eq_left ta]
  exact al.2 (.inr ⟨t, ht, ta, rfl⟩)
theorem facts_full (made : w.Sane) (able : ableTo deep w [.ofList (f :: upTo vs.length)] q = some after) (enough : deep ≤ 1000000000) (al : Alike (.ofList vs) q) :
    ∀ v ∈ w.facts f vs, ∀ x ∈ v.items, x.den ≠ .nil := by
  intro v hv x hx
  simp only [World.facts, numbers_eq] at hv
  obtain ⟨e', he, rfl⟩ := List.mem_map.1 (mem_of_distinct (by simpa [project] using hv))
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact facts_known made able enough al e' he t ht

/-- **A name gives just the facts that it has** with these values, where φ leaves a value open. -/
theorem facts_says (made : w.Sane) (able : ableTo deep w [.ofList (f :: upTo vs.length)] q = some after) (enough : deep ≤ 1000000000)
    (al : Alike (.ofList vs) q) (xs : List Obj) : (∃ v ∈ w.facts f vs, v.den = .seq xs) ↔
      w.meaning.P f.den xs ∧ xs.length = vs.length ∧ ∀ (i : Nat) (v : Ob), vs[i]? = some v → v.den ≠ .nil → xs[i]? = some v.den := by
  have s := ask_says made able enough al
  have known := facts_known made able enough al
  obtain ⟨h, -⟩ := single_able (M := w.meaning) meaning_kind deep _ _ _ _ (good_upTo _) able
  have g := all_good (good_upTo vs.length)
  simp only [World.facts, numbers_eq]
  constructor
  · rintro ⟨v, hv, ev⟩
    obtain ⟨e', he, rfl⟩ := List.mem_map.1 (mem_of_distinct (by simpa [project] using hv))
    have own : Agrees e' fun i => (e'.part i).den := fun i _ _ => rfl
    obtain ⟨a, hold⟩ := (s.1 _).1 ⟨e', he, own⟩
    have hold := (holds_leg h _ _).1 (hold _ (List.mem_singleton.2 rfl))
    rw [Ob.den_ofList, values_mean own g (known e' he)] at ev
    have ev := Obj.seq.inj ev
    rw [ev] at hold
    refine ⟨hold, by rw [← ev]; simp, fun i v hi n => ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    have := a (i + 1) (by omega) (by simp [part_ofList, List.getD_eq_getElem?_getD, hi, n])
    rw [← ev, means_up, ite_eq_left lt]
    refine congrArg some (this.symm.trans ?_)
    simp [part_ofList, List.getD_eq_getElem?_getD, hi]
  · rintro ⟨hp, len, fill⟩
    have a : Agrees (.ofList vs) (given xs) := by
      intro i hi n
      have e : (Ob.ofList vs).part i = (vs[i - 1]?).getD .nil := by simp [part_ofList, hi, List.getD_eq_getElem?_getD]
      rw [e] at n ⊢
      cases hv : vs[i - 1]? with
      | none => rw [hv] at n; simp at n
      | some v =>
        rw [hv] at n
        have := fill _ _ hv n
        simp only [given, List.getD_eq_getElem?_getD, this, Option.getD_some]
    have m := mean_upTo xs
    rw [len] at m
    obtain ⟨e', he, a'⟩ := (s.1 (given xs)).2 ⟨a, fun leg hl => by rw [List.mem_singleton.1 hl, holds_leg h, m]; exact hp⟩
    obtain ⟨y, hy, ey⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values (upTo vs.length) e)) he)
    refine ⟨y, by simpa [project] using hy, ?_⟩
    rw [ey, Ob.den_ofList, values_mean a' g (known e' he), m]

end Ast
