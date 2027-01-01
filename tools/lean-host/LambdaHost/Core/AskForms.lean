import LambdaHost.Core.AskMeaning
import LambdaHost.Core.ReachReads
/-
EACH FORM OF A QUERY ANSWERS ITS ROWS. The forms of Core.Ask that make rows from a query's sources, proved to answer
what Query.rows says of them (Core.AskMeaning): a projection, a value appended, a first value spliced in, the joins
through an index of the second source, the rows of one source that are not the other's, and a row for each value of a
column. Those that use dedup are proved of the mu, over a table that holds lambda/base's definitions; the others of evF,
which Core.Bridge carries to it.
-/
namespace Core.Ask
open Mu Algebra Reach

theorem given_some {b : Bool} {rs out : List Row} (h : given b rs = some out) :
    b = true ∧ rs.length < 2 ^ 62 ∧ out = rs := by
  simp only [given] at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    cases h
    exact ⟨hb.1, hb.2, rfl⟩
  · cases h

theorem ddS_len {α : Type} [DecidableEq α] : ∀ xs : List α, (ddS xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    rw [ddS]
    split
    · exact Nat.le_succ_of_le (ddS_len xs)
    · simpa using ddS_len xs

theorem concat_rows {α : Type} (xs : List α) (f : α → List Row) :
    prim "concat" (.q (xs.map fun x => rowsO (f x))) = some (rowsO (xs.flatMap f)) := by
  have h := prim_concat (xs.map fun x => (f x).map Obj.q)
  rw [List.map_map] at h
  refine Eq.trans h ?_
  rw [rowsO, List.map_flatMap, List.flatMap_def]

/-- A form applied to each of a list, whatever the list's items are made of. -/
theorem mapped {α : Type} {f : Form} {enc out : α → Obj} {xs : List α} {v : Obj}
    (h : ∀ a ∈ xs, evF f (enc a) = some (out a)) (hv : Obj.q (xs.map out) = v) :
    ((xs.map enc).mapM (evF f)).map .q = some v := by
  rw [mapM_map_some _ _ out xs h, ← hv]; rfl

section
variable {a b : Obj}
theorem sel1 : evF (.sel 1) (.q [a, b]) = some a := rfl
theorem sel2 : evF (.sel 2) (.q [a, b]) = some b := rfl
end

/-! ## Rows of one source -/

theorem evF_pickF {cs : List Col} {r : Row} (h : ∀ c ∈ cs, c.i < K ∧ c.of r = some (c.val r)) :
    evF pickF (.q [colsO cs, .q r]) = some (.q (pick cs r)) := by
  rw [pickF, evF_comp, colsO, evF_prim, prim_distr, Option.bind_some, List.map_map, evF_alpha,
    mapM_map_some (evF (colF K)) _ (·.val r) cs (fun c hc => by
      show evF (colF K) (.q [c.obj, .q r]) = _
      rw [colF_at c r K (h c hc).1, (h c hc).2])]
  rfl

theorem mapM_follows {f : Obj → Option Obj} {g : Row → Option Row} (h : ∀ r s, g r = some s → f (.q r) = some (.q s)) :
    ∀ {rs out : List Row}, rs.mapM g = some out → (rs.map Obj.q).mapM f = some (out.map .q)
  | [], out, he => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at he
    subst he; rfl
  | r :: rs, out, he => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨s, hs, ss, hss, rfl⟩ := he
    simp only [List.map_cons, List.mapM_cons, h r s hs, mapM_follows h hss, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]

section once
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd hq

/-- Rows, each once. -/
theorem once {f : Form} {x : Obj} {rs : List Row} (h : Ans defs reg f x (rowsO rs)) (small : rs.length < 2 ^ 62) :
    Ans defs reg (.comp (.prim "dedup") f) x (rowsO (ddS rs)) := by
  have := Ans.dedup hd hq (xs := rs.map Obj.q) h (by simpa using small)
  rw [dedupL_emb beq_rows] at this
  exact this

theorem projF_run {cs : List Col} {rs : List Row} (h : ∀ c ∈ cs, c.on rs = true) (small : rs.length < 2 ^ 62) :
    Ans defs reg projF (.q [colsO cs, rowsO rs]) (rowsO (ddS (rs.map (pick cs)))) := by
  refine once hd hq (.pure hd ?_ ?_) (by simpa using small)
  · simp [Form.usesDedup, pickF, colF_noDedup]
  · rw [evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map, evF_alpha]
    exact mapped (out := fun r => Obj.q (pick cs r)) (fun r hr => evF_pickF fun c hc =>
      ⟨(on_of (h c hc)).1, (on_of (h c hc)).2 r hr⟩) (by rw [rowsO, List.map_map]; rfl)

theorem pairwithF_run {v : Obj} {rs : List Row} (small : rs.length < 2 ^ 62) :
    Ans defs reg pairwithF (.q [v, rowsO rs]) (rowsO (ddS (rs.map (· ++ [v])))) := by
  refine once hd hq (.pure hd rfl ?_) (by simpa using small)
  rw [evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map, evF_alpha,
    mapM_map_some _ _ (fun r : Row => Obj.q (r ++ [v])) rs (fun r _ => by
      show prim "concat" (.q [.q r, .q [v]]) = _
      exact prim_concat2 r [v])]
  simp only [Option.map_some, rowsO, List.map_map]
  rfl

theorem flatF_run {rs out : List Row} (h : rs.mapM spliced = some out) (small : out.length < 2 ^ 62) :
    Ans defs reg flatF (rowsO rs) (rowsO (ddS out)) := by
  refine once hd hq (.pure hd rfl ?_) small
  rw [rowsO, evF_alpha, mapM_follows (g := spliced) (fun r s hs => ?_) h]
  · rfl
  · unfold spliced at hs
    split at hs
    · rename_i ys r
      cases hs
      show (prim "tl" (.q (.q ys :: r))).bind (fun t => prim "concat" (.q [.q ys, t])) = _
      rw [prim_tl, Option.bind_some, prim_concat2]
    · cases hs

end once

/-! ## Rows found by their first value -/

theorem keyedF_find (hs : List Row) (h : ∀ r ∈ hs, r ≠ []) (small : hs.length < 2 ^ 62) :
    ∃ ix, evF keyedF (rowsO hs) = some ix ∧
      ∀ k, evF (.prim "theta:at_key") (.q [k, ix]) = some (rowsO (hs.filter fun r => decide (r.head? = some k))) := by
  obtain ⟨ix, hix, hf⟩ := Keyed.keyed_find (hs.map .q) (fun o ho => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (h r hr)
    exact ⟨a, l, rfl⟩) (by simpa using small)
  refine ⟨ix, ?_, fun k => ?_⟩
  · show (prim "id" (rowsO hs)).bind (fun v => prim "theta:keyed" (.q [.n 1, v])) = _
    rw [prim_id, Option.bind_some]
    exact hix
  · rw [evF_prim, JoinForm.prim_atKey, (hf k).1, rowsO, List.filter_map]
    refine congrArg (fun l => some (Obj.q (l.map Obj.q))) (List.filter_congr fun r hr => ?_)
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (h r hr)
    show Obj.beq a k = _
    rw [beq_dec]
    simp

/-! ### The joins -/

theorem evF_joinF {gs hs : List Row} (hg : ∀ g ∈ gs, 1 < g.length) (hh : ∀ h ∈ hs, h ≠ [])
    (small : hs.length < 2 ^ 62) : evF joinF (.q [rowsO gs, rowsO hs]) = some (rowsO (joined gs hs)) := by
  obtain ⟨ix, hix, look⟩ := keyedF_find hs hh small
  have one : ∀ g ∈ gs, evF joinOneF (.q [.q g, ix]) =
      some (rowsO ((hs.filter fun h => decide (h.head? = g[1]?)).map (g ++ ·.tail))) := by
    intro g hg'
    obtain ⟨w, hw⟩ : ∃ w, g[1]? = some w := ⟨_, List.getElem?_eq_getElem (hg g hg')⟩
    have h1 : evF (.comp (.sel 2) (.sel 1)) (.q [.q g, ix]) = some w := by
      rw [evF_comp, sel1, Option.bind_some, evF_sel]
      exact hw
    have h2 : evF (.comp (.prim "theta:at_key") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))) (.q [.q g, ix]) =
        some (rowsO (hs.filter fun h => decide (h.head? = g[1]?))) := by
      rw [evF_comp, evF_pair, h1, sel2, hw]
      exact look w
    rw [joinOneF, evF_comp, evF_comp, evF_pair, sel1, h2]
    show (prim "distl" (.q [.q g, .q ((hs.filter _).map .q)])).bind _ = _
    rw [prim_distl, Option.bind_some, List.map_map, evF_alpha]
    refine mapped (out := fun h : Row => Obj.q (g ++ h.tail)) (fun h hh' => ?_) (by rw [rowsO, List.map_map]; rfl)
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hh h (List.mem_filter.mp hh').1)
    exact prim_concat2 g l
  have h0 : evF (.comp (.prim "distr") (.pair (.sel 1) (.comp keyedF (.sel 2)))) (.q [rowsO gs, rowsO hs]) =
      some (.q (gs.map fun g => .q [.q g, ix])) := by
    rw [evF_comp, evF_pair, evF_comp, sel1, sel2, Option.bind_some, Option.bind_some, hix]
    show prim "distr" (.q [.q (gs.map .q), ix]) = _
    rw [prim_distr, List.map_map]
    rfl
  rw [joinF, evF_comp, evF_comp, h0, Option.bind_some, evF_alpha, mapM_map_some _ _ _ gs one, Option.map_some,
    Option.bind_some, evF_prim]
  exact concat_rows gs _

def onO (on : List (Col × Col)) : Obj := .q (on.map fun p => .q [p.1.obj, p.2.obj])

/-- The columns of a pair are each on their side's rows. -/
def Both (on : List (Col × Col)) (l r : Row) : Prop :=
  ∀ p ∈ on, (p.1.i < K ∧ p.1.of l = some (p.1.val l)) ∧ p.2.i < K ∧ p.2.of r = some (p.2.val r)

theorem evF_agreeF {on : List (Col × Col)} {l r : Row} (h : Both on l r) :
    evF agreeF (.q [onO on, .q [.q l, .q r]]) = some (tv (agree on l r)) := by
  have he : ∀ p ∈ on, evF eqAtF (.q [.q [p.1.obj, p.2.obj], .q [.q l, .q r]]) =
      some (tv (decide (p.1.val l = p.2.val r))) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h p hp
    have e1 : evF (.comp (colF K) (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 1) (.sel 2))))
        (.q [.q [p.1.obj, p.2.obj], .q [.q l, .q r]]) = some (p.1.val l) := by
      rw [evF_comp]
      show evF (colF K) (.q [p.1.obj, .q l]) = _
      rw [colF_at _ _ K h1, h2]
    have e2 : evF (.comp (colF K) (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2))))
        (.q [.q [p.1.obj, p.2.obj], .q [.q l, .q r]]) = some (p.2.val r) := by
      rw [evF_comp]
      show evF (colF K) (.q [p.2.obj, .q r]) = _
      rw [colF_at _ _ K h3, h4]
    rw [eqAtF, evF_comp, evF_pair, e1, e2]
    simp only [Option.bind_some, evF_prim, prim_eq, beq_dec]
  have hl : evF (.comp (.alpha eqAtF) (.comp (.prim "distr") (.pair (.sel 1) (.sel 2))))
      (.q [onO on, .q [.q l, .q r]]) = some (.q (on.map fun p => tv (decide (p.1.val l = p.2.val r)))) := by
    rw [evF_comp, evF_comp, evF_pair, sel1, sel2]
    show (prim "distr" (.q [.q (on.map _), .q [.q l, .q r]])).bind _ = _
    rw [prim_distr, Option.bind_some, List.map_map, evF_alpha]
    exact mapped he rfl
  rw [agreeF, evF_comp, evF_comp, evF_pair, hl]
  show (prim "member" (.q [F, .q _])).bind _ = _
  rw [prim_member, Option.bind_some, evF_prim, prim_not]
  congr 2
  rw [agree]
  clear hl he h
  induction on with
  | nil => rfl
  | cons p on ih =>
    simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_or, ih]
    cases decide (p.1.val l = p.2.val r) <;> rfl

theorem evF_withEachF {on : List (Col × Col)} {l : Row} {rs : List Row} (h : ∀ r ∈ rs, Both on l r) :
    evF withEachF (.q [.q [onO on, .q l], rowsO rs]) = some (rowsO ((rs.filter (agree on l)).map (l ++ ·))) := by
  have ht : ∀ r ∈ rs, evF (.comp agreeF (.pair (.comp (.sel 1) (.sel 1)) (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
      (.q [.q [onO on, .q l], .q r]) = some (tv (agree on l r)) := fun r hr => evF_agreeF (h r hr)
  rw [withEachF, evF_comp, evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map,
    evF_filter _ _ (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      show (evF _ (.q [.q [onO on, .q l], .q r])).isSome = true
      rw [ht r hr]; rfl), Option.bind_some, List.filter_map, evF_alpha]
  refine mapped (out := fun r : Row => Obj.q (l ++ r)) (fun r _ => prim_concat2 l r) ?_
  rw [rowsO, List.map_map]
  refine congrArg (fun l' : List Row => Obj.q (l'.map fun r => Obj.q (l ++ r))) (List.filter_congr fun r hr => ?_)
  show holds (evF _ (.q [.q [onO on, .q l], .q r])) = _
  rw [ht r hr, holds_tv]

/-- Rows keyed by their value at a column. -/
theorem keyAt_find {c : Col} {rs : List Row} (h : c.on rs = true) (small : rs.length < 2 ^ 62) :
    ∃ ix, evF (.comp keyedF (.comp (.alpha keyAtF) (.prim "distl"))) (.q [c.obj, rowsO rs]) = some ix ∧
      ∀ k, evF (.comp (.alpha (.prim "tl")) (.prim "theta:at_key")) (.q [k, ix]) =
        some (rowsO (rs.filter fun r => decide (c.val r = k))) := by
  obtain ⟨hc, hv⟩ := on_of h
  obtain ⟨ix, hix, look⟩ := keyedF_find (rs.map fun r => c.val r :: r) (fun r hr => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact List.cons_ne_nil _ _) (by simpa using small)
  refine ⟨ix, ?_, fun k => ?_⟩
  · rw [evF_comp, evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map, evF_alpha,
      mapped (out := fun r : Row => Obj.q (c.val r :: r)) (fun r hr => by
        show evF keyAtF (.q [c.obj, .q r]) = _
        rw [keyAtF, evF_comp, evF_pair, colF_at c r K hc, hv r hr]
        exact prim_apndl _ _) rfl, Option.bind_some, ← hix, rowsO, List.map_map]
    rfl
  · rw [evF_comp, look, Option.bind_some, rowsO, evF_alpha, List.filter_map, List.map_map]
    refine mapped (out := Obj.q) (fun r _ => prim_tl _ _) ?_
    rw [rowsO]
    refine congrArg (fun l : List Row => Obj.q (l.map Obj.q)) (List.filter_congr fun r _ => ?_)
    simp

theorem evF_crossF (ls rs : List Row) :
    evF crossF (.q [rowsO ls, rowsO rs]) = some (rowsO (ls.flatMap fun l => rs.map (l ++ ·))) := by
  rw [crossF, evF_comp, evF_comp, rowsO, evF_prim, prim_distr, Option.bind_some, List.map_map, evF_alpha,
    mapM_map_some _ _ (fun l : Row => rowsO (rs.map (l ++ ·))) ls (fun l _ => by
      show (prim "distl" (.q [.q l, .q (rs.map .q)])).bind _ = _
      rw [prim_distl, Option.bind_some, List.map_map, evF_alpha]
      exact mapped (out := fun r : Row => Obj.q (l ++ r)) (fun r _ => prim_concat2 l r)
        (by rw [rowsO, List.map_map]; rfl)), Option.map_some, Option.bind_some, evF_prim]
  exact concat_rows ls _

theorem evF_joinonF {on : List (Col × Col)} {ls rs : List Row}
    (h : ∀ p ∈ on, p.1.on ls = true ∧ p.2.on rs = true) (small : rs.length < 2 ^ 62) :
    evF joinonF (.q [onO on, .q [rowsO ls, rowsO rs]]) = some (rowsO (matched on ls rs)) := by
  have hn : evF (.comp (.prim "null") pairsOf) (.q [onO on, .q [rowsO ls, rowsO rs]]) = some (tv on.isEmpty) := by
    show prim "null" (.q (on.map _)) = _
    rw [prim_null, List.isEmpty_map]
  rw [joinonF, Compare.evF_cond_tv hn]
  cases on with
  | nil =>
    simp only [List.isEmpty_nil, if_true]
    rw [evF_comp, show evF (.pair lOf rOf) (.q [onO [], .q [rowsO ls, rowsO rs]]) = some (.q [rowsO ls, rowsO rs])
      from rfl, Option.bind_some, evF_crossF]
    have all_ : ∀ l : Row, rs.filter (agree [] l) = rs := fun l => List.filter_eq_self.mpr fun r _ => rfl
    simp only [matched, all_]
  | cons p on =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
    obtain ⟨hl, hr⟩ := h p (List.mem_cons_self ..)
    obtain ⟨ix, hix, look⟩ := keyAt_find hr small
    have both : ∀ l ∈ ls, ∀ r ∈ rs, Both (p :: on) l r := fun l hl' r hr' q hq =>
      ⟨⟨(on_of (h q hq).1).1, (on_of (h q hq).1).2 l hl'⟩, (on_of (h q hq).2).1, (on_of (h q hq).2).2 r hr'⟩
    have one : ∀ l ∈ ls, evF joinonOneF (.q [.q l, .q [onO (p :: on), ix]]) =
        some (rowsO ((rs.filter (agree (p :: on) l)).map (l ++ ·))) := by
      intro l hl'
      have h1 : evF (.comp (colF K) (.pair (.comp (.sel 1) (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))) (.sel 1)))
          (.q [.q l, .q [onO (p :: on), ix]]) = some (p.1.val l) := by
        rw [evF_comp]
        show evF (colF K) (.q [p.1.obj, .q l]) = _
        rw [colF_at _ _ K (on_of hl).1, (on_of hl).2 l hl']
      have h2 : evF (.comp (.alpha (.prim "tl")) (.comp (.prim "theta:at_key") (.pair
          (.comp (colF K) (.pair (.comp (.sel 1) (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))) (.sel 1)))
          (.comp (.sel 2) (.sel 2))))) (.q [.q l, .q [onO (p :: on), ix]]) =
          some (rowsO (rs.filter fun r => decide (p.2.val r = p.1.val l))) := by
        rw [evF_comp, evF_comp, evF_pair, h1]
        exact look (p.1.val l)
      rw [joinonOneF, evF_comp, evF_pair, h2]
      show evF withEachF (.q [.q [onO (p :: on), .q l], rowsO _]) = _
      rw [evF_withEachF fun r hr' => both l hl' r (List.mem_filter.mp hr').1, List.filter_filter]
      refine congrArg (fun l' => some (rowsO (l'.map (l ++ ·)))) (List.filter_congr fun r _ => ?_)
      simp only [agree, List.all_cons]
      by_cases e : p.1.val l = p.2.val r
      · simp [e]
      · simp [e]
    have h0 : evF (.comp (.prim "distr") (.pair lOf (.pair pairsOf (.comp keyedF (.comp (.alpha keyAtF)
        (.comp (.prim "distl") (.pair (.comp (.sel 2) (.comp (.sel 1) pairsOf)) rOf)))))))
        (.q [onO (p :: on), .q [rowsO ls, rowsO rs]]) =
          some (.q (ls.map fun l => .q [.q l, .q [onO (p :: on), ix]])) := by
      have hk : evF (.comp keyedF (.comp (.alpha keyAtF) (.comp (.prim "distl")
          (.pair (.comp (.sel 2) (.comp (.sel 1) pairsOf)) rOf)))) (.q [onO (p :: on), .q [rowsO ls, rowsO rs]]) =
          some ix := by
        rw [← hix, evF_comp, evF_comp, evF_comp, evF_comp, evF_comp]
        rfl
      rw [evF_comp, evF_pair, evF_pair, hk]
      show prim "distr" (.q [.q (ls.map .q), .q [onO (p :: on), ix]]) = _
      rw [prim_distr, List.map_map]
      rfl
    rw [evF_comp, evF_comp, h0, Option.bind_some, evF_alpha, mapM_map_some _ _ _ ls one, Option.map_some,
      Option.bind_some, evF_prim]
    exact concat_rows ls _

theorem evF_minusF {ls rs : List Row} (hl : ∀ l ∈ ls, l ≠ []) (hr : ∀ r ∈ rs, r ≠ []) (small : rs.length < 2 ^ 62) :
    evF minusF (.q [rowsO ls, rowsO rs]) = some (rowsO (ls.filter fun l => !decide (l ∈ rs))) := by
  obtain ⟨ix, hix, look⟩ := keyedF_find rs hr small
  have ht : ∀ l ∈ ls, evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1)
      (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))) (.q [.q l, ix]) =
      some (tv !decide (l ∈ rs)) := by
    intro l hl'
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hl l hl')
    rw [evF_comp, evF_comp, evF_pair, evF_comp, evF_pair, sel1, sel2,
      show evF (.comp (.sel 1) (.sel 1)) (.q [.q (a :: l), ix]) = some a from rfl]
    simp only [Option.bind_some, look, evF_prim, rowsO, prim_member, prim_not]
    congr 3
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨r, ⟨hr', _⟩, rfl⟩, he⟩
      rw [beq_rows, decide_eq_true_eq] at he
      exact he ▸ hr'
    · intro hm
      exact ⟨_, ⟨_, ⟨hm, rfl⟩, rfl⟩, (DS.beq_iff _ _).mpr rfl⟩
  have h0 : evF (.comp (.prim "distr") (.pair (.sel 1) (.comp keyedF (.sel 2)))) (.q [rowsO ls, rowsO rs]) =
      some (.q (ls.map fun l => .q [.q l, ix])) := by
    rw [evF_comp, evF_pair, evF_comp, sel1, sel2, Option.bind_some, Option.bind_some, hix]
    show prim "distr" (.q [.q (ls.map .q), ix]) = _
    rw [prim_distr, List.map_map]
    rfl
  rw [minusF, evF_comp, evF_comp, h0, Option.bind_some, evF_filter _ _ (fun y hy => by
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hy
    rw [ht l hl']; rfl), Option.bind_some, List.filter_map, evF_alpha]
  refine mapped (out := Obj.q) (fun _ _ => rfl) ?_
  rw [rowsO]
  refine congrArg (fun l : List Row => Obj.q (l.map Obj.q)) (List.filter_congr fun l hl' => ?_)
  show holds (evF _ (.q [.q l, ix])) = _
  rw [ht l hl', holds_tv]

theorem evF_unionF {ls rs : List Row} (hl : ∀ l ∈ ls, l ≠ []) (hr : ∀ r ∈ rs, r ≠ []) (small : ls.length < 2 ^ 62) :
    evF unionF (.q [rowsO ls, rowsO rs]) = some (rowsO (ls ++ rs.filter fun r => !decide (r ∈ ls))) := by
  have h : evF (.comp minusF (.pair (.sel 2) (.sel 1))) (.q [rowsO ls, rowsO rs]) =
      some (rowsO (rs.filter fun r => !decide (r ∈ ls))) := by
    rw [evF_comp, evF_pair, sel1, sel2]
    exact evF_minusF hr hl small
  rw [unionF, evF_comp, evF_pair, h, sel1]
  simp only [rowsO, List.map_append]
  exact prim_concat2 _ _

/-! ## A row for each value of a column -/

section groups
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd hq

theorem groupsF_run {c : Col} {rs : List Row} (h : c.on rs = true) (small : rs.length < 2 ^ 62) :
    Ans defs reg groupsF (.q [c.obj, rowsO rs])
      (.q ((ddS (rs.map c.val)).map fun v => .q [v, rowsO (group c rs v)])) := by
  obtain ⟨hc, hv⟩ := on_of h
  obtain ⟨ix, hix, look⟩ := keyAt_find h small
  have hvals : evF (.comp (.alpha (colF K)) (.prim "distl")) (.q [c.obj, rowsO rs]) = some (.q (rs.map c.val)) := by
    rw [evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map, evF_alpha,
      mapM_map_some _ _ c.val rs (fun r hr => by
        show evF (colF K) (.q [c.obj, .q r]) = _
        rw [colF_at c r K hc, hv r hr])]
    rfl
  have h1 : Ans defs reg (.comp (.prim "dedup") (.comp (.alpha (colF K)) (.prim "distl"))) (.q [c.obj, rowsO rs])
      (.q (ddS (rs.map c.val))) := by
    have := Ans.dedup hd hq (.pure hd (by simp [Form.usesDedup, colF_noDedup]) hvals) (by simpa using small)
    have he := dedupL_emb (enc := (id : Obj → Obj)) beq_dec (rs.map c.val)
    rw [List.map_id, List.map_id] at he
    rw [he] at this
    exact this
  refine .comp hd (.comp hd (.pair hd h1 (.pure hd (by simp [Form.usesDedup, keyedF, keyAtF, colF_noDedup]) hix))
    (.pure (v := .q ((ddS (rs.map c.val)).map fun v => .q [v, ix])) hd rfl (by rw [evF_prim, prim_distr])))
    (.pure hd rfl ?_)
  rw [evF_alpha, mapM_map_some _ _ (fun v => Obj.q [v, rowsO (group c rs v)]) _ (fun v _ => ?_)]
  · rfl
  · have := look v
    rw [evF_comp] at this
    rw [evF_pair, sel1, evF_comp, evF_comp, evF_pair, sel1, sel2]
    simp only [Option.bind_some]
    rw [this]
    rfl

/-- ntoa writes a number's numeral. -/
theorem ntoa_run (hn : defs["ntoa"]? = some L.«ntoa») (ht : defs["system:numtext"]? = some L.«system:numtext»)
    (hu : DedupDefs defs) (k : Nat) : Ans defs reg (.prim "ntoa") (.n k) (.a (toString k)) := by
  show Den defs reg (.s "ntoa") (.n k) = some (.s (toString k))
  rw [Den_def defs reg hn, show L.«ntoa» = .q #[.s "COND", .s "system:isnum", .s "system:numtext",
    form "COMP" [.n 1, form "CONST" [.q #[]]]] from rfl, eIf hd.base, Den_isnum_n hu]
  show Den defs reg (.s "system:numtext") (.n k) = _
  rw [Den_def defs reg ht, show L.«system:numtext» = lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")),
    S(A("CONS"), A("id")))) from rfl]
  simp only [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [Den_implode hu "" [.n k] (by simp [isAtomV])]
  simp only [List.map_cons, List.map_nil, txt, String.intercalate_singleton]
  rfl

theorem countF_run (hn : defs["ntoa"]? = some L.«ntoa») (ht : defs["system:numtext"]? = some L.«system:numtext»)
    (hu : DedupDefs defs) {c : Col} {rs : List Row} (h : c.on rs = true) (small : rs.length < 2 ^ 62) :
    Ans defs reg countF (.q [c.obj, rowsO rs])
      (rowsO ((ddS (rs.map c.val)).map fun v => [v, .a (toString (group c rs v).length)])) := by
  rw [show rowsO ((ddS (rs.map c.val)).map fun v => [v, .a (toString (group c rs v).length)]) =
    .q ((ddS (rs.map c.val)).map fun v => .q [v, .a (toString (group c rs v).length)]) by
      rw [rowsO, List.map_map]; rfl]
  refine .comp hd (groupsF_run hd hq h small) (.each hd (enc := fun v => Obj.q [v, rowsO (group c rs v)])
    (out := fun v => Obj.q [v, .a (toString (group c rs v).length)]) fun v _ => ?_)
  refine .cons hd (.pure hd rfl rfl) (.cons hd ?_ (.nil hd))
  refine .comp hd (.pure (v := .n (group c rs v).length) hd rfl ?_) (ntoa_run hd hq hn ht hu _)
  show prim "length" (.q ((group c rs v).map .q)) = _
  rw [prim_length, List.length_map]

theorem foldF_run {f : Fold} {c o : Col} {rs out : List Row} (h : c.on rs = true) (ho : o.on rs = true)
    (small : rs.length < 2 ^ 62) (he : (ddS (rs.map c.val)).mapM (fun v =>
      (evF f.form (.q ((group c rs v).map o.val))).map fun x => [v, x]) = some out) :
    Ans defs reg (foldF f.form) (.q [.q [c.obj, o.obj], rowsO rs]) (rowsO out) := by
  obtain ⟨hk, hv⟩ := on_of ho
  have hx : Ans defs reg (.comp (.prim "distl") (.pair (.comp (.sel 2) (.sel 1)) (.comp groupsF (.pair
      (.comp (.sel 1) (.sel 1)) (.sel 2))))) (.q [.q [c.obj, o.obj], rowsO rs])
      (.q ((ddS (rs.map c.val)).map fun v => .q [o.obj, .q [v, rowsO (group c rs v)]])) :=
    .comp hd (.pair hd (.pure (v := o.obj) hd rfl rfl) (.comp hd (.pure (v := .q [c.obj, rowsO rs]) hd rfl rfl)
      (groupsF_run hd hq h small))) (.pure hd rfl (by rw [evF_prim, prim_distl, List.map_map]; rfl))
  refine .comp hd hx (.pure hd ?_ ?_)
  · cases f <;> simp [Form.usesDedup, listF, valsF, colF_noDedup, Fold.form] <;> decide
  rw [evF_alpha]
  have : ∀ (vs : List Obj) (out : List Row), vs.mapM (fun v =>
      (evF f.form (.q ((group c rs v).map o.val))).map fun x => [v, x]) = some out →
      (vs.map fun v => Obj.q [o.obj, .q [v, rowsO (group c rs v)]]).mapM
        (evF (listF [.comp (.sel 1) (.sel 2), .comp f.form valsF])) = some (out.map .q) := by
    intro vs
    induction vs with
    | nil =>
      intro out he
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at he
      subst he; rfl
    | cons v vs ih =>
      intro out he
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.map_eq_some_iff] at he
      obtain ⟨_, ⟨x, hx, rfl⟩, ss, hss, rfl⟩ := he
      have hvals : evF valsF (.q [o.obj, .q [v, rowsO (group c rs v)]]) = some (.q ((group c rs v).map o.val)) := by
        rw [valsF, evF_comp, evF_comp, evF_pair, sel1,
          show evF (.comp (.sel 2) (.sel 2)) (.q [o.obj, .q [v, rowsO (group c rs v)]]) =
            some (rowsO (group c rs v)) from rfl]
        show (prim "distl" (.q [o.obj, .q ((group c rs v).map .q)])).bind _ = _
        rw [prim_distl, Option.bind_some, List.map_map, evF_alpha,
          mapM_map_some _ _ o.val _ (fun r hr => by
            show evF (colF K) (.q [o.obj, .q r]) = _
            rw [colF_at o r K hk, hv r (List.mem_filter.mp hr).1])]
        rfl
      have hone : evF (listF [.comp (.sel 1) (.sel 2), .comp f.form valsF]) (.q [o.obj, .q [v, rowsO (group c rs v)]]) =
          some (.q [v, x]) := by
        rw [evF_listF]
        simp only [List.mapM_cons, List.mapM_nil, evF_comp f.form, hvals, Option.bind_some, hx, Option.pure_def,
          Option.bind_eq_bind, show evF (.comp (.sel 1) (.sel 2)) (.q [o.obj, .q [v, rowsO (group c rs v)]]) = some v
            from rfl, Option.map_some]
      rw [List.map_cons, List.mapM_cons, hone, ih ss hss]
      rfl
  rw [this _ out he]
  rfl

end groups

end Core.Ask
