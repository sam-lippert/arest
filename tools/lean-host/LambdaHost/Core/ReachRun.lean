import LambdaHost.Core.ReachLoop
import LambdaHost.Core.ReachModel

/-! # The loop as it is run

The emitted program (Plan.reachV) computes the loop of ReachLoop, wherever the store's reads answer as they do there. -/
namespace Core.Reach
open Mu Algebra

/-! ## What a form answers -/

section
variable {defs : Defs} {reg : Reg}

/-- The evaluator answers v for a form at x. -/
def Ans (defs : Defs) (reg : Reg) (f : Form) (x v : Obj) : Prop := Den defs reg f.toV x.toV = some v.toV

variable (hd : CoreDefs defs)
include hd

theorem Ans.pure {f : Form} (hu : f.usesDedup = false) {x v : Obj} (h : evF f x = some v) : Ans defs reg f x v :=
  bridge_pure hd f hu x v h

theorem Ans.comp {f g : Form} {x u v : Obj} (hg : Ans defs reg g x u) (hf : Ans defs reg f u v) :
    Ans defs reg (.comp f g) x v := by
  simp only [Ans, Form.toV] at *
  rw [Den_comp2 hd.base, hg, Option.bind_some, hf]

theorem Ans.pair {f g : Form} {x u v : Obj} (hf : Ans defs reg f x u) (hg : Ans defs reg g x v) :
    Ans defs reg (.pair f g) x (.q [u, v]) := by
  simp only [Ans, Form.toV] at *
  rw [show V.q #[V.s "CONS", f.toV, g.toV] = form "CONS" [f.toV, g.toV] from rfl, Den_cons reg hd.base]
  simp [hf, hg]

theorem Ans.each {α : Type} {f : Form} {enc out : α → Obj} {xs : List α}
    (h : ∀ a ∈ xs, Ans defs reg f (enc a) (out a)) :
    Ans defs reg (.alpha f) (.q (xs.map enc)) (.q (xs.map out)) := by
  simp only [Ans, Form.toV, toV_q]
  rw [show V.q #[V.s "ALPHA", f.toV] = form "ALPHA" [f.toV] from rfl, Den_alpha defs reg hd.base.alpha]
  have : ((xs.map enc).map Obj.toV).mapM (Den defs reg f.toV) = some ((xs.map out).map Obj.toV) := by
    rw [List.map_map, List.map_map]
    exact mapM_map_some _ _ _ xs h
  rw [show ((xs.map enc).map Obj.toV).toArray.toList = (xs.map enc).map Obj.toV from rfl, this]
  rfl

theorem Ans.nil {x : Obj} : Ans defs reg (listF []) x (.q []) := .pure hd rfl rfl

theorem Ans.cons {f : Form} {fs : List Form} {x v : Obj} {vs : List Obj} (hf : Ans defs reg f x v)
    (hs : Ans defs reg (listF fs) x (.q vs)) : Ans defs reg (listF (f :: fs)) x (.q (v :: vs)) :=
  .comp hd (.pair hd hf hs) (.pure hd rfl (by rw [evF_prim, prim_apndl]))

theorem Ans.op {k : String} {f : Form} {x u v : Obj} (hk : (k == "dedup") = false) (hf : Ans defs reg f x u)
    (h : prim k u = some v) : Ans defs reg (op k f) x v := .comp hd hf (.pure (f := .prim k) hd hk h)

theorem Ans.bin {k : String} {f g : Form} {x a b v : Obj} (hk : (k == "dedup") = false) (hf : Ans defs reg f x a)
    (hg : Ans defs reg g x b) (h : prim k (.q [a, b]) = some v) : Ans defs reg (bin k f g) x v :=
  .op hd hk (.pair hd hf hg) h

omit hd in
theorem Ans.dedup (hd : CoreDefs defs) (hq : DedupSpec defs reg) {f : Form} {x : Obj} {xs : List Obj}
    (hf : Ans defs reg f x (.q xs)) (small : xs.length < 2 ^ 62) : Ans defs reg (Reach.op "dedup" f) x (.q (dedupL xs)) :=
  .comp hd hf (hq xs (by omega))

end

/-! ## Values and facts written as objects -/

def fillO (x : Filled) : Obj := .q [.n x.1, .a x.2]

theorem fillO_inj {x y : Filled} : Obj.beq (fillO x) (fillO y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [DS.beq_iff, decide_eq_true_eq]
  constructor
  · intro h
    simp only [fillO, Obj.q.injEq, List.cons.injEq, Obj.n.injEq, Obj.a.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  · rintro rfl; rfl

theorem obj_inj {f g : Fact} : Obj.beq f.obj g.obj = decide (f = g) := by
  apply Bool.eq_iff_iff.mpr
  rw [DS.beq_iff, decide_eq_true_eq]
  constructor
  · intro h
    simp only [Fact.obj, Obj.q.injEq, List.cons.injEq, Obj.a.injEq] at h
    refine Prod.ext h.1 ?_
    have := congrArg (List.map fun o => match o with | Obj.a s => s | _ => "") h.2
    simpa [List.map_map, Function.comp_def] using this
  · rintro rfl; rfl

theorem dedupL_emb {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y)) :
    ∀ xs : List α, dedupL (xs.map enc) = (ddS xs).map enc
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, dedupL, any_beq_emb enc h, ddS, dedupL_emb h xs]
    by_cases hx : x ∈ xs <;> simp [hx]

theorem except_emb {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y))
    (xs ys : List α) : except (xs.map enc) (ys.map enc) = (xs.filter fun x => !decide (x ∈ ys)).map enc := by
  rw [except, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by simp only [Function.comp_apply, any_beq_emb enc h]

theorem each_ev {α : Type} {f : Form} {enc out : α → Obj} {xs : List α} (h : ∀ a ∈ xs, evF f (enc a) = some (out a)) :
    evF (.alpha f) (.q (xs.map enc)) = some (.q (xs.map out)) := by
  rw [evF_alpha, mapM_map_some _ _ out xs h]; rfl

/-! ## A value at a position, and what an emit says -/

theorem valueAt_correct (m : Nat) (xs : List String) : ∀ k i, 0 < i → (i ≤ m → m < i + k → m - 1 < xs.length) →
    evF (valueAt i k) (.q [.n m, .q (xs.map .a)]) = some (.a (if i ≤ m ∧ m < i + k then xs.getD (m - 1) "" else ""))
  | 0, i, _, _ => by
    rw [valueAt, evF_const, ite_eq_right (by omega)]
  | k + 1, i, hi, h => by
    have test : evF (bin "eq" (.sel 1) (.const (.n i))) (.q [.n m, .q (xs.map .a)]) = some (tv (m == i)) := by
      simp only [bin, op, evF_comp, evF_pair, evF_sel, evF_const, evF_prim, Nat.sub_self, List.getElem?_cons_zero,
        Option.bind_some, prim_eq]
      rfl
    rw [valueAt, Compare.evF_cond_tv test]
    by_cases he : m = i
    · subst he
      have hl := h (Nat.le_refl _) (by omega)
      haveI : NeZero m := ⟨by omega⟩
      simp only [beq_self_eq_true, ↓reduceIte, Nat.le_refl, true_and, show m < m + (k + 1) by omega]
      rw [evF_comp, evF_sel 2, show ([Obj.n m, .q (xs.map .a)][2 - 1]?) = some (.q (xs.map .a)) from rfl, Option.bind_some,
        evF_sel, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some]
      simp [hl]
    · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte]
      rw [valueAt_correct m xs k (i + 1) (by omega) fun h1 h2 => h (by omega) (by omega)]
      congr 3
      simp only [eq_iff_iff]
      omega

private theorem value_of {f : Fact} {width : Nat} (hw : f.2.length ≤ width) {j : Nat} (hj : j < f.2.length) :
    evF (valueAt 2 width) (.q [.n (j + 2), f.obj]) = some (.a (f.2.getD j "")) := by
  have := valueAt_correct (j + 2) (f.1 :: f.2) width 2 (by omega) (by simp; omega)
  rw [show f.obj = .q ((f.1 :: f.2).map .a) from rfl, this, ite_eq_left (by omega)]
  rfl

theorem emitF_correct {width : Nat} {f : Fact} (hw : f.2.length ≤ width) {e : Emit} (he : e.within f.2.length = true) :
    evF (emitF width) (.q [f.obj, e.obj]) = some (.q ((e.fill f).toList.map fillO)) := by
  simp only [Emit.within, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  have value : evF (Form.comp (valueAt 2 width) (.pair (.comp (.sel 2) (.sel 2)) (.sel 1))) (.q [f.obj, e.obj]) =
      some (.a (valueAt? f e.pos)) := by
    rw [evF_comp, show evF (.pair (.comp (.sel 2) (.sel 2)) (.sel 1)) (.q [f.obj, e.obj]) =
      some (.q [.n ((e.pos.map (· + 2)).getD 0), f.obj]) from rfl, Option.bind_some]
    cases hp : e.pos with
    | none =>
      have := valueAt_correct 0 (f.1 :: f.2) width 2 (by omega) (by omega)
      rw [show f.obj = .q ((f.1 :: f.2).map .a) from rfl]
      simpa [valueAt?] using this
    | some j =>
      have hj : j < f.2.length := by simpa [hp] using he.1
      rw [Option.map_some, Option.getD_some, value_of hw hj]
      simp [valueAt?, hj]
  have pair : evF (listF [listF [.comp (.sel 3) (.sel 2),
      Form.comp (valueAt 2 width) (.pair (.comp (.sel 2) (.sel 2)) (.sel 1))]]) (.q [f.obj, e.obj]) =
      some (.q [fillO (e.tag, valueAt? f e.pos)]) := by
    have inner : evF (listF [.comp (.sel 3) (.sel 2),
        Form.comp (valueAt 2 width) (.pair (.comp (.sel 2) (.sel 2)) (.sel 1))]) (.q [f.obj, e.obj]) =
        some (fillO (e.tag, valueAt? f e.pos)) := by
      rw [evF_listF, List.mapM_cons, List.mapM_cons, value]; rfl
    rw [evF_listF, List.mapM_cons, inner]; rfl
  have consts : evF (.comp (.sel 1) (.sel 2)) (.q [f.obj, e.obj]) =
      some (.q (e.consts.map fun (i, c) => .q [.n (i + 2), .a c])) := rfl
  have none? : evF (op "null" (.comp (.sel 1) (.sel 2))) (.q [f.obj, e.obj]) = some (tv e.consts.isEmpty) := by
    rw [op, evF_comp, consts, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  simp only [emitF]
  rw [Compare.evF_cond_tv none?, pair]
  have each : ∀ c ∈ e.consts, evF (op "not" (bin "eq" (.comp (valueAt 2 width)
      (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.comp (.sel 2) (.sel 2)))) (.q [f.obj, .q [.n (c.1 + 2), .a c.2]]) =
      some (tv !(f.2[c.1]? == some c.2)) := by
    intro c hc
    have hl := he.2 c hc
    simp only [op, bin, evF_comp, evF_pair]
    rw [show ((evF (.sel 2) (.q [f.obj, .q [.n (c.1 + 2), .a c.2]])).bind (evF (.sel 1))) = some (.n (c.1 + 2)) from rfl,
      show evF (.sel 1) (.q [f.obj, .q [.n (c.1 + 2), .a c.2]]) = some f.obj from rfl]
    simp only [Option.bind_some, value_of hw hl]
    rw [show ((evF (.sel 2) (.q [f.obj, .q [.n (c.1 + 2), .a c.2]])).bind (evF (.sel 2))) = some (.a c.2) from rfl]
    simp only [Option.bind_some, evF_prim, prim_eq, prim_not, beq_atoms]
    congr 3
    apply Bool.eq_iff_iff.mpr
    simp [hl]
  have misses : evF (op "null" (pickF (op "not" (bin "eq" (.comp (valueAt 2 width)
      (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.comp (.sel 2) (.sel 2)))) (bin "distl" (.sel 1) (.comp (.sel 1) (.sel 2)))))
      (.q [f.obj, e.obj]) = some (tv (e.consts.all fun c => f.2[c.1]? == some c.2)) := by
    have rows : evF (bin "distl" (.sel 1) (.comp (.sel 1) (.sel 2))) (.q [f.obj, e.obj]) =
        some (.q (e.consts.map fun c => .q [f.obj, .q [.n (c.1 + 2), .a c.2]])) := by
      rw [bin, op, evF_comp, evF_pair, consts, show evF (.sel 1) (.q [f.obj, e.obj]) = some f.obj from rfl]
      simp only [Option.bind_some, evF_prim, prim_distl, List.map_map]
      rfl
    rw [show (op "null" (pickF (op "not" (bin "eq" (.comp (valueAt 2 width)
      (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.comp (.sel 2) (.sel 2)))) (bin "distl" (.sel 1) (.comp (.sel 1) (.sel 2))))) =
      .comp (.prim "null") (.comp (.filter (op "not" (bin "eq" (.comp (valueAt 2 width)
      (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.comp (.sel 2) (.sel 2))))) (bin "distl" (.sel 1) (.comp (.sel 1) (.sel 2))))
      from rfl, evF_comp, evF_comp, rows, Option.bind_some, evF_filter _ _ (by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        rw [each c hc]; rfl), Option.bind_some, evF_prim, prim_null]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true]
    constructor
    · intro h c hc
      have := h _ (List.mem_map_of_mem hc)
      rw [each c hc, holds_tv] at this
      simpa using this
    · intro h y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      rw [each c hc, holds_tv, h c hc]
      simp
  cases hn : e.consts.isEmpty with
  | true =>
    have : e.consts = [] := List.isEmpty_iff.mp hn
    simp [Emit.fill, this]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Compare.evF_cond_tv misses, Emit.fill]
    cases (e.consts.all fun c => f.2[c.1]? == some c.2)
    · rfl
    · simpa using pair

/-- What each emit says of each fact. -/
def fillsOf (es : List Emit) (fs : List Fact) : List Filled := es.flatMap fun e => fs.filterMap e.fill

private theorem filterMap_flat {α β : Type} (g : α → Option β) : ∀ xs : List α,
    xs.filterMap g = xs.flatMap fun x => (g x).toList
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.flatMap_cons, ← filterMap_flat g xs]
    cases g x <;> rfl

theorem emitsF_correct {width : Nat} {fs : List Fact} {es : List Emit} (hw : ∀ f ∈ fs, f.2.length ≤ width)
    (he : ∀ f ∈ fs, ∀ e ∈ es, e.within f.2.length = true) :
    evF (emitsF width) (.q [popObj fs, .q (es.map Emit.obj)]) = some (.q ((fillsOf es fs).map fillO)) := by
  have test : evF (op "null" (.sel 2)) (.q [popObj fs, .q (es.map Emit.obj)]) = some (tv es.isEmpty) := by
    rw [op, evF_comp, show evF (.sel 2) (.q [popObj fs, .q (es.map Emit.obj)]) = some (.q (es.map Emit.obj)) from rfl,
      Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  rw [emitsF, Compare.evF_cond_tv test]
  cases es with
  | nil => rfl
  | cons e0 es0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    generalize e0 :: es0 = es at *
    have one : ∀ e ∈ es, evF (op "concat" (.comp (.alpha (emitF width)) (.prim "distr"))) (.q [popObj fs, e.obj]) =
        some (.q ((fs.filterMap e.fill).map fillO)) := by
      intro e hm
      have := mapM_map_some (evF (emitF width)) ((fun y => Obj.q [y, e.obj]) ∘ Fact.obj)
        (fun f => Obj.q ((e.fill f).toList.map fillO)) fs fun f hf => emitF_correct (hw f hf) (he f hf e hm)
      rw [op, evF_comp, evF_comp, evF_prim, popObj, prim_distr, Option.bind_some, evF_alpha, List.map_map,
        this, Option.map_some, Option.bind_some, evF_prim, prim_concat_map, filterMap_flat, List.map_flatMap]
    simp only [op, each, evF_comp, evF_pair]
    rw [show evF (.sel 1) (.q [popObj fs, .q (es.map Emit.obj)]) = some (popObj fs) from rfl,
      show evF (.sel 2) (.q [popObj fs, .q (es.map Emit.obj)]) = some (.q (es.map Emit.obj)) from rfl]
    simp only [Option.bind_some, evF_prim, prim_distl, List.map_map, evF_alpha]
    have := mapM_map_some (evF (op "concat" (.comp (.alpha (emitF width)) (.prim "distr"))))
      ((fun z => Obj.q [popObj fs, z]) ∘ Emit.obj) (fun e => Obj.q ((fs.filterMap e.fill).map fillO)) es one
    simp only [op] at this
    rw [this, Option.map_some, Option.bind_some, evF_prim, prim_concat_map, fillsOf, List.map_flatMap]

theorem valueAt_noDedup : ∀ k i, (valueAt i k).usesDedup = false
  | 0, _ => rfl
  | k + 1, i => by simp [valueAt, bin, op, Form.usesDedup, valueAt_noDedup k]

theorem emitsF_noDedup (width : Nat) : (emitsF width).usesDedup = false := by
  simp [emitsF, emitF, op, bin, nilF, each, pickF, listF, Form.usesDedup, valueAt_noDedup]

/-! ## Rows found by their first -/

theorem gather_getD {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] (k : κ) : ∀ l : List (κ × List α),
    (gather l).getD k [] = (l.filter (·.1 == k)).flatMap (·.2)
  | [] => by simp [gather]
  | (k', xs) :: l => by
    have ih := gather_getD k l
    simp only [gather, List.foldr_cons, Std.HashMap.getD_insert] at ih ⊢
    rw [List.filter_cons]
    by_cases h : k' = k
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
      rw [ih]
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem keyed_find {α : Type} (L : List α) (key : α → Obj) (rest : α → List Obj) (hn : L.length < 2 ^ 62) (k : Obj) :
    prim "theta:at_key" (.q [k, Sql.keyed (L.map fun d => .q (key d :: rest d))]) =
      some (.q ((L.filter fun d => Obj.beq (key d) k).map fun d => .q (key d :: rest d))) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map fun d => .q (key d :: rest d))
    (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hn)
  rw [Sql.keyed, hix, Option.getD_some, JoinForm.prim_atKey, (hk k).1, List.filter_map]
  rfl

private theorem beq_n (a b : Nat) : Obj.beq (.n a) (.n b) = (a == b) := rfl

private theorem filter_nodup {t : Tag} : ∀ {ts : List Tag}, ts.Nodup →
    ts.filter (· == t) = if t ∈ ts then [t] else []
  | [], _ => rfl
  | a :: ts, h => by
    obtain ⟨ha, h⟩ := List.nodup_cons.mp h
    rw [List.filter_cons, filter_nodup h]
    by_cases e : a = t
    · subst e; simp [ha]
    · simp [e, Ne.symm e]

/-- The tags whose values say something. -/
def Plan.sources (p : Plan) : List Tag :=
  (Std.HashSet.ofList (p.flows.map (·.1) ++ p.gives.map (·.1) ++ p.reads.map (·.1.src))).toList

theorem mem_sources {p : Plan} {t : Tag} :
    t ∈ p.sources ↔ t ∈ p.flows.map (·.1) ∨ t ∈ p.gives.map (·.1) ∨ t ∈ p.reads.map (·.1.src) := by
  rw [Plan.sources, Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem, Std.HashSet.contains_ofList,
    List.contains_iff_mem, List.mem_append, List.mem_append, or_assoc]

theorem sources_nodup (p : Plan) : p.sources.Nodup := by
  have := Std.HashSet.distinct_toList (m := Std.HashSet.ofList
    (p.flows.map (·.1) ++ p.gives.map (·.1) ++ p.reads.map (·.1.src)))
  exact this.imp fun h e => by simp [e] at h

private theorem length_sources (p : Plan) : p.sources.length ≤ p.flows.length + p.gives.length + p.reads.length := by
  have := nodup_length_le p.sources (p.flows.map (·.1) ++ p.gives.map (·.1) ++ p.reads.map (·.1.src)) (sources_nodup p)
    fun t ht => by simpa [or_assoc] using mem_sources.mp ht
  simpa [Nat.add_assoc] using this

def roleO (r : Node × List Emit) : Obj := .q [.q [.a r.1.ft, .n ((r.1.pos.getD 0) + 1)], .q (r.2.map Emit.obj)]
def wholeO (r : Node × List Emit) : Obj := .q [.a r.1.ft, .q (r.2.map Emit.obj)]
def Plan.byRole (p : Plan) (t : Tag) := p.reads.filter fun r => r.1.src == t && r.1.pos.isSome
def Plan.byType (p : Plan) (t : Tag) := p.reads.filter fun r => r.1.src == t && r.1.pos.isNone

/-- What a tag's values say, as the loop looks it up. -/
def Plan.entryO (p : Plan) (t : Tag) : Obj :=
  .q [.n t, .q ((p.flows.filter (·.1 == t)).map fun f => .n f.2), .q ((p.gives.filter (·.1 == t)).map fun g => fillO g.2),
    .q ((p.byRole t).map roleO), .q ((p.byType t).map wholeO)]

private theorem rows_of {α : Type} {key : α → Tag} {g : α → List Obj} {q : α → Bool} {enc : α → Obj}
    (h : ∀ r, g r = if q r then [enc r] else []) (t : Tag) : ∀ l : List α,
    ((l.map fun r => (key r, g r)).filter (·.1 == t)).flatMap (·.2) = (l.filter fun r => key r == t && q r).map enc
  | [] => rfl
  | x :: l => by
    have ih := rows_of (key := key) h t l
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    cases hs : (key x == t)
    · simpa using ih
    · have hx := h x
      cases hq : q x <;> simp [hq] at hx <;> simp [ih, hx]

theorem entry_found {p : Plan} (small : p.flows.length + p.gives.length + p.reads.length < 2 ^ 62) (t : Tag) :
    prim "theta:at_key" (.q [.n t, p.actions]) = some (.q (if t ∈ p.sources then [p.entryO t] else [])) := by
  have flows : ((p.flows.map fun (s, t) => (s, [Obj.n t])).filter (·.1 == t)).flatMap (·.2) =
      (p.flows.filter (·.1 == t)).map fun f => .n f.2 := by
    simpa using rows_of (key := fun f : Tag × Tag => f.1) (g := fun f => [Obj.n f.2]) (q := fun _ => true)
      (enc := fun f => .n f.2) (fun _ => rfl) t p.flows
  have gives : ((p.gives.map fun (s, t, v) => (s, [Obj.q [.n t, .a v]])).filter (·.1 == t)).flatMap (·.2) =
      (p.gives.filter (·.1 == t)).map fun g => fillO g.2 := by
    have := rows_of (key := fun f : Tag × Tag × String => f.1) (g := fun f => [fillO f.2]) (q := fun _ => true)
      (enc := fun f => fillO f.2) (fun _ => rfl) t p.gives
    simp only [Bool.and_true] at this
    exact this
  have roles : ((p.reads.map fun (n, es) => (n.src, roleRead n es)).filter (·.1 == t)).flatMap (·.2) =
      (p.byRole t).map roleO :=
    rows_of (key := fun r : Node × List Emit => r.1.src) (g := fun r => roleRead r.1 r.2)
      (q := fun r => r.1.pos.isSome) (enc := roleO)
      (fun r => by simp only [roleRead, roleO]; cases r.1.pos <;> simp) t p.reads
  have whole : ((p.reads.map fun (n, es) => (n.src, wholeRead n es)).filter (·.1 == t)).flatMap (·.2) =
      (p.byType t).map wholeO :=
    rows_of (key := fun r : Node × List Emit => r.1.src) (g := fun r => wholeRead r.1 r.2)
      (q := fun r => r.1.pos.isNone) (enc := wholeO)
      (fun r => by simp only [wholeRead, wholeO]; cases r.1.pos <;> simp) t p.reads
  rw [Plan.actions, show (Std.HashSet.ofList (p.flows.map (·.1) ++ p.gives.map (·.1) ++ p.reads.map (·.1.src))).toList =
    p.sources from rfl]
  rw [keyed_find p.sources (.n ·) _ (Nat.lt_of_le_of_lt (length_sources p) small) (.n t)]
  simp only [beq_n]
  rw [filter_nodup (sources_nodup p)]
  split
  · rw [List.map_singleton]
    simp only [gather_getD]
    rw [flows, gives, roles, whole, Plan.entryO]
  · rfl

/-! ## The values of each tag -/

def groupO (g : Tag × List String) : Obj := .q [.n g.1, .q (g.2.map fun x => fillO (g.1, x))]

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd hq

theorem groupsF_run {xs : List Filled} (small : xs.length < 2 ^ 62) :
    Ans defs reg Ask.groupsF (.q [.n 1, .q (xs.map fillO)]) (.q ((groupsOf xs).map groupO)) := by
  have col : ∀ x : Filled, evF (Ask.colF Ask.K) (.q [.n 1, fillO x]) = some (.n x.1) := fun x => rfl
  have cols : evF (.comp (.alpha (Ask.colF Ask.K)) (.prim "distl")) (.q [.n 1, .q (xs.map fillO)]) =
      some (.q ((xs.map (·.1)).map .n)) := by
    rw [evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map, List.map_map]
    exact each_ev fun x _ => col x
  let row := fun x : Filled => Obj.q [.n x.1, .n x.1, .a x.2]
  have rows : evF (.comp (.alpha Ask.keyAtF) (.prim "distl")) (.q [.n 1, .q (xs.map fillO)]) =
      some (.q (xs.map row)) := by
    rw [evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map]
    refine each_ev fun x _ => ?_
    simp only [Function.comp_apply, Ask.keyAtF, evF_comp, evF_pair, col, Option.bind_some]
    rfl
  have keyed : evF (.comp Ask.keyedF (.comp (.alpha Ask.keyAtF) (.prim "distl"))) (.q [.n 1, .q (xs.map fillO)]) =
      some (Sql.keyed (xs.map row)) := by
    obtain ⟨ix, hix, _⟩ := Keyed.keyed_find (xs.map row)
      (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using small)
    rw [evF_comp, rows, Option.bind_some, Ask.keyedF, evF_comp, evF_pair, evF_const, Option.bind_some, evF_prim, prim_id,
      Option.bind_some, Option.bind_some, evF_prim, Agg.prim_keyedP, hix, Sql.keyed, hix, Option.getD_some]
  have tagsOf : Ans defs reg (.comp (.prim "dedup") (.comp (.alpha (Ask.colF Ask.K)) (.prim "distl")))
      (.q [.n 1, .q (xs.map fillO)]) (.q ((ddS (xs.map (·.1))).map .n)) := by
    have := Ans.dedup hd hq (.pure hd (by rfl) cols) (by simpa using small)
    rwa [dedupL_emb (enc := .n) fun a b => by rw [beq_n]; rfl] at this
  refine .comp hd (.comp hd (.pair hd tagsOf (.pure hd (by rfl) keyed)) (.pure (f := .prim "distr") hd (by rfl)
    (by rw [evF_prim, prim_distr, List.map_map]))) ?_
  rw [groupsOf, List.map_map]
  refine .each hd fun t _ => .pure hd (by rfl) ?_
  simp only [evF_pair, evF_comp]
  rw [show evF (.sel 1) (((fun y => Obj.q [y, Sql.keyed (xs.map row)]) ∘ Obj.n) t) = some (.n t) from rfl,
    show evF (.sel 2) (((fun y => Obj.q [y, Sql.keyed (xs.map row)]) ∘ Obj.n) t) = some (Sql.keyed (xs.map row)) from rfl]
  simp only [Option.bind_some, evF_prim]
  rw [keyed_find xs (fun x => .n x.1) (fun x => [.n x.1, .a x.2]) small (.n t), Option.bind_some, evF_alpha,
    mapM_map_some _ _ (fun x : Filled => fillO x) _ fun x _ => by rw [evF_prim, prim_tl]; rfl]
  simp only [Option.map_some, Option.bind_some, Function.comp_apply, groupO, beq_n, List.map_map]
  congr 5
  refine List.map_congr_left fun x hx => ?_
  have := (List.mem_filter.mp hx).2
  simp only [beq_iff_eq] at this
  simp [fillO, ← this]

/-! ## The reads -/

/-- The store's read forms answer as s does, each fact with the roles its type has. -/
structure Reads (defs : Defs) (reg : Reg) (p : Plan) (load : Form) (db : Obj) (s : Store)
    (w : String → Option Nat) : Prop where
  role : ∀ r ∈ p.reads, ∀ j, r.1.pos = some j → ∀ xs, xs.length < 2 ^ 62 →
    Ans defs reg (.prim "app:roleSets") (.q [db, .q [.q [.a r.1.ft, .n (j + 1)]], .q (xs.map .a)])
      (popObj (s.role r.1.ft j xs))
  whole : ∀ r ∈ p.reads, r.1.pos = none →
    Ans defs reg load (.q [db, .q [.a r.1.ft]]) (popObj (s.whole r.1.ft))
  width : ∀ r ∈ p.reads, ∀ xs, ∀ f ∈ s.ask r.1 xs, w r.1.ft = some f.2.length

/-- Each emit names a role its fact type has, of which there are at most width. -/
structure Fitting (p : Plan) (w : String → Option Nat) (width : Nat) : Prop where
  seeds : ∀ r ∈ p.seeds, ∀ n, w r.1 = some n → n ≤ width ∧ ∀ e ∈ r.2, e.within n = true
  reads : ∀ r ∈ p.reads, ∀ n, w r.1.ft = some n → n ≤ width ∧ ∀ e ∈ r.2, e.within n = true
  seeded : p.seeds.length < 2 ^ 62
  asking : p.keys.length < 2 ^ 62
  small : p.flows.length + p.gives.length + p.reads.length < 2 ^ 62

omit hd hq in
theorem Plan.runs_fitting {p : Plan} {arity : List (String × Nat)} (h : p.runs arity = true) :
    Fitting p (fun k => (widths arity)[k]?) (widest arity) := by
  simp only [Plan.runs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨fun r hr n hn => by simpa [hn] using h1 r hr, fun r hr n hn => by simpa [hn] using h2 r hr, h3, h4, h5⟩

/-- What a read answers: the tags its facts fill, and the facts. -/
def gotO (s : Store) (xs : List String) (r : Node × List Emit) : Obj :=
  .q [.q ((fillsOf r.2 (s.ask r.1 xs)).map fillO), popObj (s.ask r.1 xs)]

variable {p : Plan} {load : Form} {db : Obj} {s : Store} {w : String → Option Nat} {width : Nat}
  (reads : Reads defs reg p load db s w) (fit : Fitting p w width)
include reads fit

omit hq in
private theorem got_run {r : Node × List Emit} (hr : r ∈ p.reads) (xs : List String) :
    Ans defs reg (.pair (.comp (emitsF width) (.pair (.sel 2) (.sel 1))) (.sel 2))
      (.q [.q (r.2.map Emit.obj), popObj (s.ask r.1 xs)]) (gotO s xs r) := by
  refine .pair hd (.comp hd (.pure hd rfl rfl) (.pure hd (emitsF_noDedup width) (emitsF_correct ?_ ?_)))
    (.pure hd rfl rfl)
  · exact fun f hf => (fit.reads r hr _ (reads.width r hr xs f hf)).1
  · exact fun f hf e he => (fit.reads r hr _ (reads.width r hr xs f hf)).2 e he

omit hq in
theorem roleF_run {r : Node × List Emit} (hr : r ∈ p.reads) {j : Nat} (hj : r.1.pos = some j) {xs : List String}
    (hx : xs.length < 2 ^ 62) :
    Ans defs reg (roleF width) (.q [roleO r, .q [db, .q (xs.map .a)]]) (gotO s xs r) := by
  refine .comp hd (.pair hd (.pure hd rfl rfl) (.comp hd (.cons hd (.pure hd rfl rfl) (.cons hd (.cons hd
    (.pure hd rfl rfl) (.nil hd)) (.cons hd (.pure hd rfl rfl) (.nil hd)))) ?_)) (got_run hd reads fit hr xs)
  have := reads.role r hr j hj xs hx
  rw [show s.ask r.1 xs = s.role r.1.ft j xs by simp [Store.ask, hj]]
  simpa [roleO, hj] using this

omit hq in
theorem wholeF_run {r : Node × List Emit} (hr : r ∈ p.reads) (hj : r.1.pos = none) (xs : List String) :
    Ans defs reg (wholeF width load) (.q [wholeO r, .q [db, .q (xs.map .a)]]) (gotO s xs r) := by
  refine .comp hd (.pair hd (.pure hd rfl rfl) (.comp hd (.pair hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl)
    (.nil hd))) ?_)) (got_run hd reads fit hr xs)
  rw [show s.ask r.1 xs = s.whole r.1.ft by simp [Store.ask, hj]]
  exact reads.whole r hr hj

/-! ## A tag's values followed -/

def saidO (p : Plan) (s : Store) (g : Tag × List String) : Obj :=
  .q [.q ((stepSpec p s g.1 g.2).1.map fillO), popObj (stepSpec p s g.1 g.2).2]

omit hq in
theorem stepF_run (t : Tag) {xs : List String} (hx : xs.length < 2 ^ 62) :
    Ans defs reg (stepF width load) (.q [db, .q (xs.map .a), p.entryO t]) (saidO p s (t, xs)) := by
  let X := Obj.q [db, .q (xs.map .a), p.entryO t]
  have flows : Ans defs reg (op "concat" (each (.prim "distl") (bin "distr" (.comp (.sel 2) (.sel 3)) (.sel 2)))) X
      (.q (((p.flows.filter (·.1 == t)).flatMap fun f => xs.map (f.2, ·)).map fillO)) := by
    refine .op hd rfl (.comp hd (.bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl) (prim_distr _ _)) ?_) (by
      rw [prim_concat_map (fun f : Tag × Tag => (xs.map (f.2, ·)).map fillO), List.map_flatMap])
    rw [List.map_map]
    refine .each hd fun f _ => .pure hd rfl ?_
    simp only [Function.comp_apply, evF_prim, prim_distl, List.map_map]
    rfl
  have gives : Ans defs reg (.comp (.sel 3) (.sel 3)) X (.q ((p.gives.filter (·.1 == t)).map fun g => fillO g.2)) :=
    .pure hd rfl rfl
  have roles : Ans defs reg (each (roleF width) (bin "distr" (.comp (.sel 4) (.sel 3)) (.pair (.sel 1) (.sel 2)))) X
      (.q ((p.byRole t).map (gotO s xs))) := by
    refine .comp hd (.bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl) (prim_distr _ _)) ?_
    rw [List.map_map]
    refine .each hd fun r hr => ?_
    obtain ⟨hr, hp⟩ := List.mem_filter.mp hr
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hp
    obtain ⟨j, hj⟩ := hp.2
    exact roleF_run hd reads fit hr hj hx
  have whole : Ans defs reg (each (wholeF width load) (bin "distr" (.comp (.sel 5) (.sel 3)) (.pair (.sel 1) (.sel 2)))) X
      (.q ((p.byType t).map (gotO s xs))) := by
    refine .comp hd (.bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl) (prim_distr _ _)) ?_
    rw [List.map_map]
    refine .each hd fun r hr => ?_
    obtain ⟨hr, hp⟩ := List.mem_filter.mp hr
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
    exact wholeF_run hd reads fit hr hp.2 xs
  refine .comp hd (.cons hd flows (.cons hd gives (.cons hd (.bin hd rfl roles whole (prim_concat2 _ _)) (.nil hd)))) ?_
  rw [← List.map_append, show p.byRole t ++ p.byType t = p.readsOf t from rfl]
  have firsts : Ans defs reg (each (.sel 1) (.sel 3)) (.q [.q (((p.flows.filter (·.1 == t)).flatMap fun f =>
      xs.map (f.2, ·)).map fillO), .q ((p.gives.filter (·.1 == t)).map fun g => fillO g.2),
      .q ((p.readsOf t).map (gotO s xs))]) (.q ((p.readsOf t).map fun r => .q ((fillsOf r.2 (s.ask r.1 xs)).map fillO))) :=
    .comp hd (.pure hd rfl rfl) (.each hd fun r _ => .pure hd rfl rfl)
  have seconds : Ans defs reg (each (.sel 2) (.sel 3)) (.q [.q (((p.flows.filter (·.1 == t)).flatMap fun f =>
      xs.map (f.2, ·)).map fillO), .q ((p.gives.filter (·.1 == t)).map fun g => fillO g.2),
      .q ((p.readsOf t).map (gotO s xs))]) (.q ((p.readsOf t).map fun r => popObj (s.ask r.1 xs))) :=
    .comp hd (.pure hd rfl rfl) (.each hd fun r _ => .pure hd rfl rfl)
  refine .pair hd (.op hd rfl (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd
    (.op hd rfl firsts (prim_concat_map _ _)) (.nil hd)))) ?_) (.op hd rfl seconds ?_)
  · have := prim_concat [((p.flows.filter (·.1 == t)).flatMap fun f => xs.map (f.2, ·)).map fillO,
      (p.gives.filter (·.1 == t)).map fun g => fillO g.2,
      (p.readsOf t).flatMap fun r => (fillsOf r.2 (s.ask r.1 xs)).map fillO]
    simp only [List.map_cons, List.map_nil] at this
    rw [this]
    simp [stepSpec, fillsOf, List.map_append, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  · rw [show (fun r : Node × List Emit => popObj (s.ask r.1 xs)) = fun r => .q ((s.ask r.1 xs).map Fact.obj) from rfl,
      prim_concat_map]
    simp [stepSpec, popObj, List.map_flatMap, List.flatMap_map]

/-! ## A round -/

omit hd hq reads fit in
/-- A tag nothing follows from says nothing. -/
theorem stepSpec_none {t : Tag} (h : t ∉ p.sources) (xs : List String) : stepSpec p s t xs = ([], []) := by
  simp only [mem_sources, not_or] at h
  have f : p.flows.filter (·.1 == t) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx he => h.1 (List.mem_map.mpr ⟨x, hx, by simpa using he⟩)
  have g : p.gives.filter (·.1 == t) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx he => h.2.1 (List.mem_map.mpr ⟨x, hx, by simpa using he⟩)
  have r : p.readsOf t = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
    h.2.2 (List.mem_map.mpr ⟨x, (mem_readsOf.mp hx).1, (mem_readsOf.mp hx).2⟩)
  simp [stepSpec, f, g, r]

/-- What the values of a tag say, where anything follows from it. -/
def saysO (p : Plan) (s : Store) (g : Tag × List String) : List Obj := if g.1 ∈ p.sources then [saidO p s g] else []

omit hq in
theorem runF_run {g : Tag × List String} (hg : g.2.length < 2 ^ 62) :
    Ans defs reg (runF width load p.actions) (.q [db, groupO g]) (.q (saysO p s g)) := by
  have entries : Ans defs reg (bin "theta:at_key" (.comp (.sel 1) (.sel 2)) (.const p.actions)) (.q [db, groupO g])
      (.q (if g.1 ∈ p.sources then [p.entryO g.1] else [])) :=
    .bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl) (entry_found fit.small g.1)
  have values : Ans defs reg (each (.sel 2) (.comp (.sel 2) (.sel 2))) (.q [db, groupO g]) (.q (g.2.map .a)) :=
    .comp hd (.pure hd rfl rfl) (.each hd fun x _ => .pure hd rfl rfl)
  have rows : Ans defs reg (each (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .sel 2])
      (bin "distl" (.pair (.sel 1) (each (.sel 2) (.comp (.sel 2) (.sel 2))))
        (bin "theta:at_key" (.comp (.sel 1) (.sel 2)) (.const p.actions)))) (.q [db, groupO g])
      (.q ((if g.1 ∈ p.sources then [p.entryO g.1] else []).map fun e => .q [db, .q (g.2.map .a), e])) :=
    .comp hd (.bin hd rfl (.pair hd (.pure hd rfl rfl) values) entries (prim_distl _ _))
      (.each hd fun e _ => .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.nil hd))))
  refine .comp hd rows ?_
  unfold saysO
  split
  · exact .each (enc := fun _ => .q [db, .q (g.2.map .a), p.entryO g.1]) (out := fun _ => saidO p s g) (xs := [()]) hd
      fun _ _ => stepF_run hd reads fit g.1 hg
  · exact .each (xs := ([] : List Unit)) (enc := fun _ => .q []) (out := fun _ => .q []) hd nofun

/-- The loop's state, as the program holds it. -/
def State.obj (db : Obj) (st : State) : Obj :=
  .q [db, .q (st.new.map fillO), .q (st.done.map fillO), popObj st.read]

/-- What the new values say, before what is had already is taken out. -/
def said (p : Plan) (s : Store) (st : State) : List Filled :=
  (groupsOf st.new).flatMap fun g => (stepSpec p s g.1 g.2).1

/-- A round's lists are of a size the machine numbers. -/
def State.Small (p : Plan) (s : Store) (st : State) : Prop :=
  (st.done ++ st.new).length < 2 ^ 62 ∧ (said p s st).length < 2 ^ 62

omit hd hq reads fit in
private theorem groups_small {xs : List Filled} {g : Tag × List String} (h : g ∈ groupsOf xs) :
    g.2.length ≤ xs.length := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  simpa using List.length_filter_le _ xs

omit hd hq reads fit in
private theorem says_flat {β : Type} (f : List Filled × List Fact → List β) (h : f ([], []) = [])
    (gs : List (Tag × List String)) :
    (gs.filter fun g => decide (g.1 ∈ p.sources)).flatMap (fun g => f (stepSpec p s g.1 g.2)) =
      gs.flatMap fun g => f (stepSpec p s g.1 g.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filter_cons, List.flatMap_cons]
    by_cases hg : g.1 ∈ p.sources
    · simp only [hg, decide_true, ↓reduceIte, List.flatMap_cons, ih]
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, ih, stepSpec_none hg, h, List.nil_append]

theorem roundF_run {st : State} (small : st.Small p s) :
    Ans defs reg (roundF width load p.actions) (st.obj db) ((roundSpec p s st).obj db) := by
  have new : st.new.length < 2 ^ 62 := by have := small.1; rw [List.length_append] at this; omega
  let gs := (groupsOf st.new).filter fun g => decide (g.1 ∈ p.sources)
  have groups : Ans defs reg (.comp Ask.groupsF (.pair (.const (.n 1)) (.sel 2))) (st.obj db)
      (.q ((groupsOf st.new).map groupO)) := .comp hd (.pure hd rfl rfl) (groupsF_run hd hq new)
  have answers : Ans defs reg (op "concat" (each (runF width load p.actions) (bin "distl" (.sel 1)
      (.comp Ask.groupsF (.pair (.const (.n 1)) (.sel 2)))))) (st.obj db) (.q (gs.map (saidO p s))) := by
    refine .op hd rfl (.comp hd (.bin hd rfl (.pure hd rfl rfl) groups (prim_distl _ _)) ?_)
      ((prim_concat_map (saysO p s) (groupsOf st.new)).trans ?_)
    · rw [List.map_map]
      exact .each hd fun g hg => runF_run hd reads fit (Nat.lt_of_le_of_lt (groups_small hg) new)
    · congr 2
      simp only [gs]
      induction groupsOf st.new with
      | nil => rfl
      | cons g l ih =>
        rw [List.flatMap_cons, List.filter_cons, ih, saysO]
        by_cases h : g.1 ∈ p.sources <;> simp [h]
  let mid := Obj.q [db, .q ((st.done ++ st.new).map fillO), popObj st.read, .q (gs.map (saidO p s))]
  refine .comp (u := mid) hd (.cons hd (.pure hd rfl rfl) (.cons hd (.bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl)
    (by rw [prim_concat2, ← List.map_append])) (.cons hd (.pure hd rfl rfl) (.cons hd answers (.nil hd))))) ?_
  have fills : Ans defs reg (op "concat" (each (.sel 1) (.sel 4))) mid (.q ((said p s st).map fillO)) := by
    refine .op hd rfl (.comp hd (.pure hd rfl rfl) (.each hd fun g _ => .pure hd rfl rfl))
      ((prim_concat_map (fun g : Tag × List String => (stepSpec p s g.1 g.2).1.map fillO) gs).trans ?_)
    rw [said, List.map_flatMap]
    exact congrArg (some ∘ Obj.q) (says_flat (fun x => x.1.map fillO) rfl _)
  have found : Ans defs reg (op "concat" (each (.sel 2) (.sel 4))) mid
      (popObj ((groupsOf st.new).flatMap fun g => (stepSpec p s g.1 g.2).2)) := by
    refine .op hd rfl (.comp hd (.pure hd rfl rfl) (.each hd fun g _ => .pure hd rfl rfl))
      ((prim_concat_map (fun g : Tag × List String => (stepSpec p s g.1 g.2).2.map Fact.obj) gs).trans ?_)
    rw [popObj, List.map_flatMap]
    exact congrArg (some ∘ Obj.q) (says_flat (fun x => x.2.map Fact.obj) rfl _)
  have fresh := Ans.comp hd (.pair hd (Ans.dedup hd hq fills (by simpa using small.2)) (.pure (f := .sel 2) hd rfl rfl))
    (.pure hd (by rfl) (diffF_correct _ ((st.done ++ st.new).map fillO) (by simpa using small.1)))
  rw [dedupL_emb (fun _ _ => fillO_inj), except_emb (fun _ _ => fillO_inj)] at fresh
  have grown : Ans defs reg (bin "concat" (.sel 3) (op "concat" (each (.sel 2) (.sel 4)))) mid
      (popObj (st.read ++ (groupsOf st.new).flatMap fun g => (stepSpec p s g.1 g.2).2)) :=
    .bin hd rfl (.pure hd rfl rfl) found (by simp only [popObj]; rw [prim_concat2, ← List.map_append])
  have := Ans.cons hd (.pure (f := .sel 1) hd rfl rfl) (.cons hd fresh (.cons hd (.pure (f := .sel 2) hd rfl rfl)
    (.cons hd grown (.nil hd))))
  simpa [State.obj, roundSpec, said, List.flatMap_map] using this

/-! ## The loop -/

/-- Rounds while a value is new, as the program runs them. -/
theorem loop_run : ∀ k (st : State), (rounds p s k st).new = [] → (∀ j < k, (rounds p s j st).Small p s) →
    Den defs reg (form "WHILE" [(op "not" (op "null" (.sel 2))).toV, (roundF width load p.actions).toV])
      (st.obj db).toV = some ((rounds p s k st).obj db).toV := by
  have test : ∀ st : State, Den defs reg (op "not" (op "null" (.sel 2))).toV (st.obj db).toV =
      some (tv !st.new.isEmpty).toV := fun st =>
    Ans.op hd rfl (.op hd rfl (.pure (f := .sel 2) hd rfl rfl) (prim_null _)) (by rw [prim_not, List.isEmpty_map])
  intro k
  induction k with
  | zero =>
    intro st still _
    rw [Den_while defs reg hd.while_, test, Option.bind_some, isT_toV, holds_tv]
    simp only [rounds] at still ⊢
    simp [still]
  | succ k ih =>
    intro st still small
    rw [Den_while defs reg hd.while_, test, Option.bind_some, isT_toV, holds_tv]
    cases he : st.new.isEmpty with
    | true => simp [rounds, he]
    | false =>
      simp only [rounds, he, Bool.false_eq_true, ↓reduceIte] at still
      simp only [Bool.not_false, ↓reduceIte, rounds, he, Bool.false_eq_true]
      rw [show Den defs reg (roundF width load p.actions).toV (st.obj db).toV = _ from
        roundF_run hd hq reads fit (small 0 (by omega)), Option.bind_some]
      refine ih _ still fun j hj => ?_
      have := small (j + 1) (by omega)
      simpa only [rounds, he, Bool.false_eq_true, ↓reduceIte] using this

/-- What the changed facts fill, before each is taken once. -/
def started (p : Plan) (E : List Fact) : List Filled :=
  E.flatMap fun f => ((p.seeds.filter (·.1 == f.1)).flatMap (·.2)).filterMap (·.fill f)

omit reads in
theorem startF_run {E : List Fact} (wide : ∀ f ∈ E, w f.1 = some f.2.length)
    (small : (started p E).length < 2 ^ 62) :
    Ans defs reg (p.startF width) (.q [db, popObj E]) ((startSpec p E).obj db) := by
  have one : ∀ f ∈ E, Ans defs reg (.comp (emitsF width) (.pair (listF [.prim "id"]) (op "concat" (each (.sel 2)
      (bin "theta:at_key" (.sel 1) (.const (Sql.keyed (p.seeds.map fun (k, es) => .q [.a k, .q (es.map Emit.obj)]))))))))
      f.obj (.q ((((p.seeds.filter (·.1 == f.1)).flatMap (·.2)).filterMap (·.fill f)).map fillO)) := by
    intro f hf
    have found : Ans defs reg (bin "theta:at_key" (.sel 1)
        (.const (Sql.keyed (p.seeds.map fun (k, es) => .q [.a k, .q (es.map Emit.obj)])))) f.obj
        (.q ((p.seeds.filter (·.1 == f.1)).map fun r => .q [.a r.1, .q (r.2.map Emit.obj)])) :=
      .bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl)
        (keyed_find p.seeds (fun r => .a r.1) (fun r => [.q (r.2.map Emit.obj)]) fit.seeded (.a f.1))
    have fills : Ans defs reg (op "concat" (each (.sel 2) (bin "theta:at_key" (.sel 1)
        (.const (Sql.keyed (p.seeds.map fun (k, es) => .q [.a k, .q (es.map Emit.obj)])))))) f.obj
        (.q (((p.seeds.filter (·.1 == f.1)).flatMap (·.2)).map Emit.obj)) := by
      refine .op hd rfl (.comp hd found (.each hd fun r _ => .pure hd rfl rfl)) ?_
      rw [prim_concat_map (fun r : String × List Emit => r.2.map Emit.obj), List.map_flatMap]
    have within : ∀ e ∈ (p.seeds.filter (·.1 == f.1)).flatMap (·.2), f.2.length ≤ width ∧ e.within f.2.length = true := by
      intro e he
      obtain ⟨⟨k, es⟩, hr, he⟩ := List.mem_flatMap.mp he
      obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
      obtain rfl : k = f.1 := by simpa using hk
      exact ⟨(fit.seeds _ hr _ (wide f hf)).1, (fit.seeds _ hr _ (wide f hf)).2 e he⟩
    refine .comp hd (.pair hd (.cons hd (.pure hd rfl (prim_id _)) (.nil hd)) fills) (.pure hd (emitsF_noDedup width) ?_)
    generalize (p.seeds.filter (·.1 == f.1)).flatMap (·.2) = es at within
    cases es with
    | nil => rfl
    | cons e es =>
      have := emitsF_correct (width := width) (fs := [f]) (es := e :: es) (fun g hg => by
        rw [List.mem_singleton.mp hg]; exact (within e List.mem_cons_self).1) (fun g hg e' he' => by
        rw [List.mem_singleton.mp hg]; exact (within e' he').2)
      rw [show Obj.q [f.obj] = popObj [f] from rfl, this, fillsOf, filterMap_flat]
      congr 4
  have all : Ans defs reg (op "concat" (each (.comp (emitsF width) (.pair (listF [.prim "id"]) (op "concat" (each (.sel 2)
      (bin "theta:at_key" (.sel 1) (.const (Sql.keyed (p.seeds.map fun (k, es) => .q [.a k, .q (es.map Emit.obj)])))))))) (.sel 2)))
      (.q [db, popObj E]) (.q ((started p E).map fillO)) := by
    refine .op hd rfl (.comp hd (.pure hd rfl rfl) (.each hd one)) ?_
    rw [prim_concat_map (fun f : Fact => (((p.seeds.filter (·.1 == f.1)).flatMap (·.2)).filterMap (·.fill f)).map fillO),
      started, List.map_flatMap]
  have := Ans.cons hd (.pure (f := .sel 1) hd rfl rfl) (.cons hd (Ans.dedup hd hq all (by simpa using small))
    (.cons hd (.pure (f := nilF) (v := .q []) hd rfl rfl) (.cons hd (.pure (f := nilF) (v := .q []) hd rfl rfl) (.nil hd))))
  rw [dedupL_emb (fun _ _ => fillO_inj)] at this
  exact this

/-- The facts read, with the facts that say which conclusions are asked for. -/
def Plan.answer (p : Plan) (st : State) : List Fact :=
  ddS st.read ++ st.done.flatMap fun x => (p.keys.filter (·.2.2 == x.1)).map fun k => (asked k.1, [x.2])

omit reads in
theorem answerF_run {st : State} (small : st.read.length < 2 ^ 62) :
    Ans defs reg p.answerF (st.obj db) (popObj (p.answer st)) := by
  have rows : Ans defs reg (op "concat" (each (.comp (.prim "distl") (.pair (.prim "id") (bin "theta:at_key" (.sel 1)
      (.const (Sql.keyed (p.keys.map fun (h, _, t) => .q [.n t, .a (asked h)])))))) (.sel 3))) (st.obj db)
      (.q (st.done.flatMap fun x => (p.keys.filter (·.2.2 == x.1)).map fun k => .q [fillO x, .q [.n k.2.2, .a (asked k.1)]])) := by
    refine .op hd rfl (.comp hd (.pure hd rfl rfl) (.each hd fun x _ => .comp hd (.pair hd (.pure hd rfl (prim_id _))
      (.bin hd rfl (.pure hd rfl rfl) (.pure hd rfl rfl) (keyed_find p.keys (fun k => .n k.2.2)
        (fun k => [.a (asked k.1)]) fit.asking (.n x.1)))) (.pure (f := .prim "distl") hd rfl (prim_distl _ _)))) ?_
    rw [prim_concat_map (fun x : Filled => ((p.keys.filter fun k => Obj.beq (.n k.2.2) (.n x.1)).map fun k =>
      Obj.q [.n k.2.2, .a (asked k.1)]).map fun z => .q [fillO x, z])]
    simp only [List.map_map, beq_n]
    rfl
  refine .bin hd rfl (Ans.dedup hd hq (.pure hd rfl rfl) (by simpa using small)) (.comp hd rows ?_) (v := popObj (p.answer st)) ?_
    (b := .q ((st.done.flatMap fun x => (p.keys.filter (·.2.2 == x.1)).map fun k => (asked k.1, [x.2])).map Fact.obj))
  · have := Ans.each (defs := defs) (reg := reg) (f := listF [.comp (.sel 2) (.sel 2), .comp (.sel 2) (.sel 1)])
      (enc := fun y : Filled × String × Option Nat × Tag => .q [fillO y.1, .q [.n y.2.2.2, .a (asked y.2.1)]])
      (out := fun y => Fact.obj (asked y.2.1, [y.1.2]))
      (xs := st.done.flatMap fun x => (p.keys.filter (·.2.2 == x.1)).map fun k => (x, k)) hd
      fun y _ => .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.nil hd))
    simpa [List.map_flatMap, List.map_map, Function.comp_def] using this
  · rw [dedupL_emb (fun _ _ => obj_inj), prim_concat2, ← List.map_append]
    rfl

/-- The program answers the facts read and those that say what is asked for, once no value is new. -/
theorem reachV_run {E : List Fact} {k : Nat} (still : (rounds p s k (startSpec p E)).new = [])
    (wide : ∀ f ∈ E, w f.1 = some f.2.length) (first : (started p E).length < 2 ^ 62)
    (small : ∀ j < k, (rounds p s j (startSpec p E)).Small p s)
    (last : (rounds p s k (startSpec p E)).read.length < 2 ^ 62) :
    Den defs reg (form "COMP" [p.answerF.toV, form "WHILE" [(op "not" (op "null" (.sel 2))).toV,
      (roundF width load p.actions).toV], (p.startF width).toV]) (Obj.q [db, popObj E]).toV =
      some (popObj (p.answer (rounds p s k (startSpec p E)))).toV := by
  rw [Den_comp defs reg hd.base.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show Den defs reg (p.startF width).toV (Obj.q [db, popObj E]).toV = _ from startF_run hd hq fit wide first,
    Option.bind_some, loop_run hd hq reads fit k _ still small, Option.bind_some]
  exact answerF_run hd hq fit last

end

/-! ## What the program answers, and what it asks of the store -/

/-- The tags a value can fill. -/
def Plan.tags (p : Plan) : List Tag :=
  (p.seeds.flatMap fun r => r.2.map (·.tag)) ++ (p.reads.flatMap fun r => r.2.map (·.tag)) ++ p.flows.map (·.2) ++
    p.gives.map (·.2.1)

/-- The values there are: those of the facts, those the plan gives, and none. -/
structure Among (p : Plan) (O : Fact → Prop) (E : List Fact) (vs : List String) : Prop where
  none : "" ∈ vs
  given : ∀ g ∈ p.gives, g.2.2 ∈ vs
  stored : ∀ f, O f → ∀ x ∈ f.2, x ∈ vs
  changed : ∀ f ∈ E, ∀ x ∈ f.2, x ∈ vs

private theorem fill_among {vs : List String} (empty : "" ∈ vs) {f : Fact} (hf : ∀ x ∈ f.2, x ∈ vs) {e : Emit}
    {x : Filled} (h : e.fill f = some x) : x.1 = e.tag ∧ x.2 ∈ vs := by
  unfold Emit.fill at h
  split at h
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp only [valueAt?]
    cases hv : e.pos.bind (f.2[·]?) with
    | none => exact empty
    | some v =>
      obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hv
      exact hf v (List.mem_of_getElem? hj)
  · cases h

/-- Every tag with every value there is. -/
def Plan.all (p : Plan) (vs : List String) : List Filled := p.tags.flatMap fun t => vs.map (t, ·)

private theorem mem_all {p : Plan} {vs : List String} {x : Filled} (ht : x.1 ∈ p.tags) (hv : x.2 ∈ vs) :
    x ∈ p.all vs := List.mem_flatMap.mpr ⟨_, ht, List.mem_map.mpr ⟨_, hv, rfl⟩⟩

private theorem step_among {p : Plan} {s : Store} {O : Fact → Prop} (answers : s.Answers O) {E : List Fact}
    {vs : List String} (among : Among p O E vs) (t : Tag) (xs : List String) (h : ∀ x ∈ xs, (t, x) ∈ p.all vs) :
    ∀ x ∈ (stepSpec p s t xs).1, x ∈ p.all vs := by
  intro x hx
  simp only [stepSpec, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp (h v hv)
    obtain ⟨v', hv', he⟩ := List.mem_map.mp hm
    obtain rfl := (Prod.mk.inj he).2
    exact mem_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp hf).1))) hv'
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have hg := (List.mem_filter.mp hg).1
    exact mem_all (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) (among.given g hg)
  · obtain ⟨_, hg, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨n, es⟩, hr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, hx⟩ := List.mem_filterMap.mp hx
    have ho : O f := by
      simp only [Store.ask] at hf
      split at hf
      · exact (answers.held _ _ _ f hf).1
      · exact (answers.heldWhole _ f hf).1
    obtain ⟨h1, h2⟩ := fill_among among.none (among.stored f ho) hx
    refine mem_all ?_ h2
    rw [h1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(n, es), (mem_readsOf.mp hr).1, List.mem_map_of_mem (f := (·.tag)) he⟩)))

private theorem start_among {p : Plan} {O : Fact → Prop} {E : List Fact} {vs : List String} (among : Among p O E vs) :
    ∀ x ∈ (startSpec p E).new, x ∈ p.all vs := by
  intro x hx
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp (mem_ddS.mp hx)
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  obtain ⟨h1, h2⟩ := fill_among among.none (among.changed f hf) hx
  refine mem_all ?_ h2
  rw [h1]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r, (List.mem_filter.mp hr).1, List.mem_map_of_mem he⟩)))

/-- What the program answers for a change, and what it asks. `done` is each value of each tag the change reaches, once.
The plan's tags hold them (Closed), the facts answered are those the plan reads of these and the values each conclusion
is asked for, and the store is asked at most once for each read of the plan for each of them, whatever else it holds. -/
structure Reached (defs : Defs) (reg : Reg) (p : Plan) (load : Form) (arity : List (String × Nat)) (db : Obj)
    (O : Fact → Prop) (E : List Fact) (vs : List String) (asks : Nat) : Prop where
  reached : ∃ (done : List Filled) (L : List Fact),
    Den defs reg (p.reachV load arity) (Obj.q [db, popObj E]).toV = some (popObj L).toV ∧
    Closed p (fun t x => (t, x) ∈ done) O (· ∈ E) ∧
    (∀ f, f ∈ L ↔ Read p (fun t x => (t, x) ∈ done) O f ∨
      ∃ k ∈ p.keys, ∃ x, (k.2.2, x) ∈ done ∧ f = (asked k.1, [x])) ∧
    done.Nodup ∧ done.length ≤ p.tags.length * vs.length ∧ asks ≤ done.length * p.reads.length

/-- **A change is loaded by what it reaches.** -/
theorem reachV_correct {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg) {p : Plan} {load : Form}
    {arity : List (String × Nat)} {db : Obj} {s : Store} (runs : p.runs arity = true)
    (reads : Reads defs reg p load db s fun k => (widths arity)[k]?) {O : Fact → Prop} (answers : s.Answers O)
    {E : List Fact} (wide : ∀ f ∈ E, (widths arity)[f.1]? = some f.2.length)
    {vs : List String} (among : Among p O E vs) (first : (started p E).length < 2 ^ 62)
    (small : ∀ j, (rounds p s j (startSpec p E)).Small p s ∧ (rounds p s j (startSpec p E)).read.length < 2 ^ 62) :
    Reached defs reg p load arity db O E vs (askedFor p s ((p.all vs).length + 1) (startSpec p E)) := by
  have start : ((startSpec p E).done ++ (startSpec p E).new).Nodup := nodup_ddS' _
  obtain ⟨still, _, cost⟩ := loop_ends (step_among answers among) ((p.all vs).length + 1) (startSpec p E)
    (by simp [startSpec]) start (start_among among)
  obtain ⟨closed, read⟩ := loop_closed answers E _ still
  have run := reachV_run hd hq reads (Plan.runs_fitting runs) still wide first (fun j _ => (small j).1) (small _).2
  obtain ⟨once, inside⟩ := rounds_once (step_among answers among) ((p.all vs).length + 1) (startSpec p E) start
    (start_among among)
  refine ⟨_, _, run, closed, fun f => ?_, once, ?_, by simpa [startSpec] using cost⟩
  · rw [Plan.answer, List.mem_append, mem_ddS, read]
    refine or_congr_right ?_
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨t, x⟩, hx, k, ⟨hk, rfl⟩, rfl⟩
      exact ⟨k, hk, x, hx, rfl⟩
    · rintro ⟨k, hk, x, hx, rfl⟩
      exact ⟨(k.2.2, x), hx, k, ⟨hk, rfl⟩, rfl⟩
  · have := nodup_length_le _ _ once inside
    have size : ∀ ts : List Tag, (ts.flatMap fun t => vs.map (t, ·)).length = ts.length * vs.length := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans this (Nat.le_of_eq (size p.tags))

end Core.Reach
