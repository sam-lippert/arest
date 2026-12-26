import Ast.Says.Facts
/-! The completing mode: a constraint that supplies the facts which it asks for holds by that, so there is no need to look for what offends it. -/
namespace Ast
open Sq

variable {w : World}

/-- Values for different variables, and for every other one what it had. -/
theorem assign : ∀ {hs : List Ob}, different hs = true → ∀ (xs : List Obj) (env : Env), hs.length = xs.length →
    ∃ env' : Env, hs.map (fun h => mean env' h.den) = xs ∧ ∀ i, (∀ h ∈ hs, h.number ≠ i) → env' i = env i
  | [], _, xs, env, len => ⟨env, by simpa [eq_comm] using len, fun _ _ => rfl⟩
  | h :: hs, _, [], _, len => by simp at len
  | h :: hs, d, x :: xs, env, len => by
    simp only [different, Bool.and_eq_true, Bool.not_eq_true', any_eq, List.any_eq_false, beq_iff_eq, isVariable] at d
    obtain ⟨⟨⟨ha, -⟩, new⟩, d⟩ := d
    obtain ⟨env1, e1, o1⟩ := assign d xs env (by simpa using len)
    refine ⟨fun i => if i = h.number then x else env1 i, ?_, fun i hi => ?_⟩
    · rw [List.map_cons, mean_den, ite_eq_left ha, ite_eq_left rfl, ← e1]
      refine congrArg (x :: ·) (List.map_congr_left fun u hu => ?_)
      rw [mean_den, mean_den]
      split
      · exact ite_eq_right (new u hu)
      · rfl
    · simp only [List.mem_cons, forall_eq_or_imp] at hi
      show (if i = h.number then x else env1 i) = env i
      rw [ite_eq_right (Ne.symm hi.1)]; exact o1 i hi.2

theorem pairs_same {xs ts : List Ob} {env env' : Env} (e : xs.map (fun t => mean env t.den) = ts.map fun t => mean env' t.den) :
    ∀ p ∈ xs.zip ts, mean env p.1.den = mean env' p.2.den := by
  induction xs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at e
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨e.1, ih e.2⟩
/-- What stands where a term stands means the same. -/
theorem standing_mean {xs ts : List Ob} {env env' : Env} (e : xs.map (fun t => mean env t.den) = ts.map fun t => mean env' t.den) (u : Ob)
    (ne : (standing (zip xs ts) u).den ≠ .nil) : mean env u.den = mean env' (standing (zip xs ts) u).den := by
  have same := pairs_same e
  unfold standing at ne ⊢
  split at ne
  · rename_i ua
    rw [ite_eq_left ua]
    split at ne
    · rename_i p hp
      have : p ∈ keep (fun p : Ob × Ob => p.1 == u) (zip xs ts) := by rw [hp]; exact .head _
      rw [keep_eq, zip_eq, List.mem_filter] at this
      rw [← (Ob.beq_iff _ _).1 this.2]; exact same p this.1
    · simp at ne
  · rename_i ua
    rw [ite_eq_right ua, mean_den, mean_den, ite_eq_right ua, ite_eq_right ua]
theorem standing_full {there : List (Ob × Ob)} {u : Ob} (ne : (standing there u).den ≠ .nil) : u.den ≠ .nil := by
  intro e
  have ua : u.atomic = false := by rw [← Ob.atomic_den, e]; rfl
  rw [standing, ua] at ne; exact ne e

/-- A leg of a path of just one fact is given back as that fact, and every other as it is. -/
theorem oneFact_is (x : Ob) : oneFact x = x ∨ ∃ y, ((x.part 1).part 3).items = [y] ∧ (x.part 1).kind = "rule" ∧ different ((x.part 1).part 2).items = true ∧
    oneFact x = .ofList (y.part 1 :: each (standing (zip ((x.part 1).part 2).items x.items.tail)) y.items.tail) := by
  unfold oneFact
  split
  · rename_i y hy
    split
    · exact .inl rfl
    · rename_i c
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Text.same, beq_iff_eq] at c
      exact .inr ⟨y, hy, c.1, c.2, rfl⟩
  · exact .inl rfl
/-- A leg of a path of just one fact says that fact. -/
theorem oneFact_says (plain : Plain w) {x : Ob} (f : Fit w x) (full : ∀ t ∈ (oneFact x).items.tail, t.den ≠ .nil) (k : Own (w.look ((oneFact x).part 1)).kind) :
    (∀ env, Holds w.meaning x.den env ↔ w.meaning.P ((oneFact x).part 1).den ((oneFact x).items.tail.map fun t => mean env t.den)) ∧
    ∃ z, Fit w z ∧ z.part 1 = (oneFact x).part 1 ∧ ∀ env, ∃ env', (oneFact x).items.tail.map (fun t => mean env t.den) = z.items.tail.map fun t => mean env' t.den := by
  have plainly : Own (w.look (x.part 1)).kind → ∀ env, Holds w.meaning x.den env ↔ w.meaning.P (x.part 1).den (x.items.tail.map fun t => mean env t.den) := by
    intro k env; rw [f.den, holds_fact _ _ _ _ (by rw [meaning_kind]; exact k), List.map_map]; rfl
  rcases oneFact_is x with e | ⟨y, hy, kr, d, e⟩
  · rw [e] at k ⊢
    exact ⟨plainly k, x, f, rfl, fun env => ⟨env, rfl⟩⟩
  rw [e] at full k ⊢
  have own : w.look (x.part 1) = x.part 1 := look_list (kind_list (by rw [kr]; decide))
  have ⟨reads, len⟩ := f.rule (by rw [own, kr])
  rw [own] at reads len
  have fy := reads.fit y (by rw [hy]; exact .head _)
  have p1 : ∀ ts, (Ob.ofList (y.part 1 :: ts)).part 1 = y.part 1 := fun _ => rfl
  have ti : ∀ ts, (Ob.ofList (y.part 1 :: ts)).items.tail = ts := fun _ => rfl
  rw [p1] at k ⊢
  rw [ti] at full ⊢
  have terms : ∀ {env env2 : Env}, x.items.tail.map (fun t => mean env t.den) = ((x.part 1).part 2).items.map (fun t => mean env2 t.den) →
      (each (standing (zip ((x.part 1).part 2).items x.items.tail)) y.items.tail).map (fun t => mean env t.den) = y.items.tail.map fun t => mean env2 t.den := by
    intro env env2 e
    rw [each_eq, List.map_map]
    refine List.map_congr_left fun u hu => ?_
    exact (standing_mean e.symm u (full _ (List.mem_map_of_mem hu))).symm
  refine ⟨fun env => ?_, y, fy, rfl, fun env => ?_⟩
  · rw [plainly (by rw [own, kr]; decide), path_says plain _ (by rw [own, kr]) (by rw [own]; exact reads), own, ruleSays_iff, hy]
    simp only [List.mem_singleton, forall_eq]
    have one : ∀ env2, Holds w.meaning y.den env2 ↔ w.meaning.P (y.part 1).den (y.items.tail.map fun t => mean env2 t.den) := by
      intro env2; rw [fy.den, holds_fact _ _ _ _ (by rw [meaning_kind]; exact k), List.map_map]; rfl
    constructor
    · rintro ⟨env2, e, h⟩; rw [terms e]; exact (one env2).1 h
    · intro h
      obtain ⟨env2, e, -⟩ := assign d (x.items.tail.map fun t => mean env t.den) env (by rw [List.length_map, len])
      exact ⟨env2, e.symm, (one env2).2 (by rw [← terms e.symm]; exact h)⟩
  · obtain ⟨env2, e, -⟩ := assign d (x.items.tail.map fun t => mean env t.den) env (by rw [List.length_map, len])
    exact ⟨env2, terms e.symm⟩

/-- A leg says what the path of its fact type says. -/
theorem asPath_says (plain : Plain w) {y : Ob} (f : Fit w y) (k : (y.part 1).atomic = true ∧ Own (w.look (y.part 1)).kind ∨ (y.part 1).kind = "rule")
    (len : y.items.tail.length = (asPath w (y.part 1)).1.length) (env : Env) : Holds w.meaning y.den env ↔
      ∃ env1 : Env, y.items.tail.map (fun t => mean env t.den) = (asPath w (y.part 1)).1.map (fun t => mean env1 t.den) ∧
        ∀ leg ∈ (asPath w (y.part 1)).2.1, Holds w.meaning leg.den env1 := by
  have plainly : Own (w.look (y.part 1)).kind → (Holds w.meaning y.den env ↔ w.meaning.P (y.part 1).den (y.items.tail.map fun t => mean env t.den)) := by
    intro k; rw [f.den, holds_fact _ _ _ _ (by rw [meaning_kind]; exact k), List.map_map]; rfl
  rcases k with ⟨a, k⟩ | k
  · rw [plainly k]
    simp only [asPath, a, ite_true, length_upTo] at len ⊢
    simp only [List.mem_singleton, forall_eq, holds_leg (show IsPredicate w (y.part 1) by rw [IsPredicate, meaning_kind]; exact k)]
    constructor
    · intro h
      have m := mean_upTo (y.items.tail.map fun t => mean env t.den)
      rw [List.length_map, len, List.map_map] at m
      exact ⟨_, m.symm, by rw [List.map_map, m]; exact h⟩
    · rintro ⟨env1, e, h⟩; rw [e]; rw [List.map_map] at h; exact h
  · have own : w.look (y.part 1) = y.part 1 := look_list (kind_list (by rw [k]; decide))
    have reads := (f.rule (by rw [own, k])).1
    rw [plainly (by rw [own, k]; decide), path_says plain _ (by rw [own, k]) reads, own, ruleSays_iff]
    simp only [asPath, kind_list (x := y.part 1) (by rw [k]; decide), Bool.false_eq_true, ite_false]

/-- What `follows` says of its result. -/
theorem follows_some {x y : Ob} (h : (follows w x y).isNil = false) :
    (follows w x y).part 1 = (oneFact x).part 1 ∧ ((oneFact x).part 1).atomic = true ∧ ((y.part 1).atomic = true ∨ (y.part 1).kind = "rule") ∧
    y.items.tail.length = (asPath w (y.part 1)).1.length ∧
    (∀ t ∈ (oneFact x).items.tail, (standing (zip y.items.tail (asPath w (y.part 1)).1) t).den ≠ .nil) ∧
    (follows w x y).part 2 = .ofList ["rule", .ofList (each (standing (zip y.items.tail (asPath w (y.part 1)).1)) (oneFact x).items.tail),
      .ofList (asPath w (y.part 1)).2.1, (asPath w (y.part 1)).2.2, .nil] := by
  unfold follows at h ⊢
  simp only at h ⊢
  split at h
  · rename_i c
    rw [ite_eq_left c]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Text.same, all_eq, List.all_eq_true, Bool.not_eq_true', each_eq, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, -⟩, c5⟩ := c
    exact ⟨rfl, c1, c2, c3, fun t ht => by have := c5 t ht; rwa [← Bool.not_eq_true, Ob.isNil_iff] at this, rfl⟩
  · simp [show Ob.nil.isNil = true from rfl] at h

/-- A name whose facts a path asks for, all of them, has facts of its own. -/
theorem own_path {y' p : Ob} {ts : List Ob} {m t : Ob} (reads : Reads w (y'.part 3).items) (e : y'.den = (Ob.ofList ["rule", .ofList ts, .ofList (asPath w p).2.1, m, t]).den)
    (a : p.atomic = true) : Own (w.look p).kind := by
  have e3 : (y'.part 3).items.map Ob.den = [(Ob.ofList (p :: upTo (w.typesOf p).length)).den] := by
    rw [← Ob.den_items, Ob.den_part, e, ← Ob.den_part, Ob.den_items]
    show ((asPath w p).2.1).map Ob.den = _
    simp only [asPath, a, ite_true]; rfl
  obtain ⟨l, hl, el⟩ : ∃ l, (y'.part 3).items = [l] ∧ l.den = (Ob.ofList (p :: upTo (w.typesOf p).length)).den := by
    cases h : (y'.part 3).items with
    | nil => simp [h] at e3
    | cons l ls =>
      cases ls with
      | nil => rw [h] at e3; exact ⟨l, rfl, by simpa using e3⟩
      | cons _ _ => simp [h] at e3
  obtain ⟨deep, q, f⟩ := reads.fit l (by rw [hl]; exact .head _)
  have p1 : (l.part 1).den = p.den := by rw [Ob.den_part, el, ← Ob.den_part]; rfl
  have kinds : (w.look (l.part 1)).kind = (w.look p).kind := by rw [← kind_den, ← kind_den, look_den w p1]
  rw [← kinds]
  refine own_fits f ?_
  have ti : l.items.tail.map Ob.den = (upTo (w.typesOf p).length).map Ob.den := by
    rw [List.map_tail, ← Ob.den_items, el, Ob.den_items]; rfl
  simp only [goodTerms, all_eq, List.all_eq_true]
  intro u hu
  obtain ⟨v, hv, ev⟩ := List.mem_map.1 (ti ▸ List.mem_map_of_mem (f := Ob.den) hu)
  have g := (goodTerm_iff v).1 (all_good (good_upTo _) v hv)
  rw [goodTerm_iff, ← Ob.atomic_den, ← Ob.den_number, Ob.den_part, Ob.den_part, ← ev]
  rwa [← Ob.atomic_den, ← Ob.den_number, Ob.den_part, Ob.den_part] at g

/-- **What a path gives of a fact type, there is no need to look for**: a denial that asks for it finds nothing in any state. -/
theorem byDefinition_clean (made : w.Sane) (none : (w.look "none").kind = "none") {dn : Ob} (h : byDefinition w dn = true) (work : Workable w dn) : Clean w dn := by
  have reads := Works.reads work
  obtain ⟨deep, enough, after, able⟩ := work
  rw [Clean, ask_none made able enough]
  intro env all
  have plain := made.plain
  unfold byDefinition at h
  split at h
  case h_2 => simp at h
  rename_i a n e
  simp only [Bool.and_eq_true, beq_iff_eq, Ob.is_iff, Text.same, Bool.or_eq_true, all_eq, List.all_eq_true, Bool.not_eq_true', any_eq, List.any_eq_false] at h
  obtain ⟨⟨n1, len⟩, giv⟩ := h
  rw [e] at all reads
  have ha := all a (.head _)
  have hn := all n (.tail _ (.head _))
  have fa := reads.fit a (.head _)
  have fn := reads.fit n (.tail _ (.head _))
  have kn : (w.look (n.part 1)).kind = "none" := by
    have : (n.part 1).den = (Ob.ofText "none").den := by rw [n1, Ob.den_ofText]
    rw [← kind_den, look_den w this, kind_den]; exact none
  obtain ⟨dn', hv, inner⟩ := fn.none kn
  rw [dn', holds_none _ _ _ _ _ (by rw [meaning_kind, kn])] at hn
  obtain ⟨b, eb⟩ : ∃ b, (n.part 2).items = [b] := List.length_eq_one_iff.1 len
  have pb : (n.part 2).part 1 = b := by unfold Ob.part at eb ⊢; simp only [eb]; rfl
  rw [pb] at giv
  rw [eb] at inner hn
  have fb := inner.fit b (.head _)
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq, den_mem] at hn
  -- a path that is one of those of a name, and gives what stands in its heads
  have source : ∀ {x y : Ob}, member ((follows w x y).part 2) (if (follows w x y).isNil then [] else sources (w.look ((follows w x y).part 1))) = true →
      (follows w x y).isNil = false ∧ (w.look ((oneFact x).part 1)).kind ≠ "least" ∧
        ∃ y' ∈ sources (w.look ((oneFact x).part 1)), y'.den = ((follows w x y).part 2).den := by
    intro x y h
    cases c : (follows w x y).isNil with
    | true => rw [c] at h; simp [member] at h
    | false =>
      rw [c] at h
      obtain ⟨y', hy, ey⟩ := (member_iff _ _).1 h
      have f := follows_some c
      rw [f.1] at hy
      exact ⟨rfl, (plain _ f.2.1).1, y', hy, ey⟩
  rcases giv with has | ⟨⟨⟨one, d⟩, shared⟩, others⟩
  · -- what the one leg says is what gives the fact of the other
    obtain ⟨c, nl, y', hy, ey⟩ := source has
    obtain ⟨-, -, kinds, len', full, shape⟩ := follows_some c
    rw [shape] at ey
    have ky : y'.kind = "rule" := by rw [← kind_den, ey, kind_den]; rfl
    have own : w.look y' = y' := look_list (kind_list (by rw [ky]; decide))
    have kb := kind_sources hy ky nl
    obtain ⟨says, z, fz, ez, trans⟩ := oneFact_says plain fb (fun t ht => standing_full (full t ht)) (by rcases kb with k | k <;> rw [k] <;> decide)
    obtain ⟨env2, e2⟩ := trans env
    obtain ⟨given, reads'⟩ := sources_says plain fz (by rw [ez]; exact kb) env2
    rw [ez] at given reads'
    have reads' := reads' y' hy ky
    obtain ⟨env1, e1, legs⟩ := (asPath_says plain fa (kinds.imp (fun k => ⟨k, own_path reads' ey k⟩) id) len' env).1 ha
    refine hn ⟨env, fun _ _ => rfl, (says env).2 ?_⟩
    rw [List.map_map] at given
    rw [e2]
    refine given.2 ⟨y', hy, ?_⟩
    rw [path_says plain y' (by rw [own, ky]) (by rw [own]; exact reads'), own, ey, ruleSays_iff]
    refine ⟨env1, ?_, legs⟩
    refine e2.symm.trans ?_
    show _ = (each (standing (zip a.items.tail (asPath w (a.part 1)).1)) (oneFact b).items.tail).map fun t => mean env1 t.den
    rw [each_eq, List.map_map]
    exact List.map_congr_left fun t ht => standing_mean e1 t (full t ht)
  · -- the fact of the one leg comes only from what the other says
    obtain ⟨c, nl, y', hy, ey⟩ := source one
    obtain ⟨f1, -, kinds, len', full, shape⟩ := follows_some c
    have ky : y'.kind = "rule" := by rw [← kind_den, ey, shape, kind_den]; rfl
    have ka := kind_sources hy ky nl
    obtain ⟨says, z, fz, ez, trans⟩ := oneFact_says plain fa (fun t ht => standing_full (full t ht)) (by rcases ka with k | k <;> rw [k] <;> decide)
    obtain ⟨env2, e2⟩ := trans env
    obtain ⟨given, reads'⟩ := sources_says plain fz (by rw [ez]; exact ka) env2
    rw [ez] at given reads'
    rw [List.map_map] at given
    have pa := (says env).1 ha
    rw [e2] at pa
    obtain ⟨y, hy2, py⟩ := given.1 pa
    change w.meaning.P y.den (z.items.tail.map fun t => mean env2 t.den) at py
    rw [← e2] at py
    -- what a rule among them has
    have rule : y.kind = "rule" → ∃ env1, (oneFact a).items.tail.map (fun t => mean env t.den) = (y.part 2).items.map (fun t => mean env1 t.den) := by
      intro k
      have own : w.look y = y := look_list (kind_list (by rw [k]; decide))
      rw [path_says plain y (by rw [own, k]) (by rw [own]; exact reads' y hy2 k), own, ruleSays_iff] at py
      obtain ⟨env1, e1, -⟩ := py; exact ⟨env1, e1⟩
    have same : y.den = ((follows w a b).part 2).den := by
      rcases others y (by rw [c, f1]; exact hy2) with t | ⟨kr, cl⟩
      · exact (Ob.beq_iff _ _).1 t
      · obtain ⟨env1, e1⟩ := rule kr
        simp only [clash, any_eq, zip_eq, List.any_eq_true, Prod.exists, Bool.and_eq_true, Bool.not_eq_true'] at cl
        obtain ⟨t, h, mem, ⟨ta, tb⟩, ne⟩ := cl
        have := pairs_same e1 (t, h) mem
        rw [mean_den, mean_den, ta, tb] at this
        rw [(Ob.beq_iff _ _).2 (by simpa using this)] at ne
        simp at ne
    rw [shape] at same ey
    have k : y.kind = "rule" := by rw [← kind_den, same, kind_den]; rfl
    have own : w.look y = y := look_list (kind_list (by rw [k]; decide))
    rw [path_says plain y (by rw [own, k]) (by rw [own]; exact reads' y hy2 k), own, same, ruleSays_iff] at py
    obtain ⟨env1, e1, legs⟩ := py
    change _ = (each (standing (zip b.items.tail (asPath w (b.part 1)).1)) (oneFact a).items.tail).map (fun t => mean env1 t.den) at e1
    rw [each_eq, List.map_map] at e1
    obtain ⟨env', e3, o3⟩ := assign d ((asPath w (b.part 1)).1.map fun t => mean env1 t.den) env (by rw [List.length_map, len'])
    refine hn ⟨env', fun v hv' => ?_, (asPath_says plain fb (kinds.imp (fun k => ⟨k, own_path (reads' y' hy ky) ey k⟩) id) len' env').2 ⟨env1, e3, legs⟩⟩
    have va : v.atomic = true := by have := hv v hv'; simp only [isVariable, Bool.and_eq_true] at this; exact this.1
    rcases shared v hv' with s | s
    · rw [mean_den, mean_den, ite_eq_left va, ite_eq_left va]; exact o3 _ s
    · obtain ⟨u, hu, eu⟩ := (member_iff _ _).1 s
      rw [← eu, standing_mean e3 u (full u hu)]
      exact (List.map_inj_left.1 e1 u hu).symm

end Ast
