import LambdaHost.Core.AskAnswers
/-
THE STORE ASKED FOR WHAT A QUERY NAMES. namesF finds the fact types a query names (evF_namesF), and app:query (queryF)
asks the store for each of those once, by the read statement the app's mapping gives it, and evaluates the query over
their rows (queryF_answers). A query that names what is no fact type is refused by those names, and one over fact types
that the store has is not (strangersF_none).
-/
namespace Core.Ask
open Mu Algebra Sql
open Reach

/-! ## The fact types a query names -/

theorem names_len : ∀ q : Query, q.names.length ≤ 2 ^ q.depth
  | .name _ => Nat.le_refl _
  | .sel s _ _ | .starts s _ _ | .contains s _ _ | .cmp s _ _ | .startscol s _ _ | .containscol s _ _ | .proj s _
  | .pairwith s _ | .flat s | .count s _ | .fold _ s _ _ => by
    have := names_len s
    simp only [Query.names, Query.depth, Nat.pow_succ]
    omega
  | .join l r _ | .joinon l r _ _ | .minus l r | .union l r => by
    have h1 := names_len l
    have h2 := names_len r
    have h3 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have h4 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    simp only [Query.names, Query.depth, Nat.pow_succ, List.length_append]
    omega

theorem namesF_noDedup (ix : Obj) : ∀ d, (namesF ix d).usesDedup = false
  | 0 => rfl
  | d + 1 => by simp [namesF, Form.usesDedup, namesF_noDedup ix d, listF, srcsF, twoF]

/-- What a query that is no name reads from. -/
theorem sources : ∀ q : Query, (∃ k, q = .name k) ∨ ∃ (as : List Obj) (srcs : List Query), q.obj = .q as ∧
    evF srcsF (.q as) = some (.q (srcs.map Query.obj)) ∧ ∀ s ∈ srcs, s.depth < q.depth ∧ ∀ k ∈ s.names, k ∈ q.names
  | .name k => .inl ⟨k, rfl⟩
  | .fold f s _ _ => .inr ⟨_, [s], rfl, by cases f <;> rfl, by simp [Query.depth, Query.names]⟩
  | .sel s _ _ | .starts s _ _ | .contains s _ _ | .cmp s _ _ | .startscol s _ _ | .containscol s _ _ | .proj s _
  | .pairwith s _ | .flat s | .count s _ => .inr ⟨_, [s], rfl, rfl, by simp [Query.depth, Query.names]⟩
  | .join l r _ | .joinon l r _ _ | .minus l r | .union l r => .inr ⟨_, [l, r], rfl, rfl, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Query.depth, Query.names, List.mem_append]
      rintro s (rfl | rfl)
      · exact ⟨by omega, fun k hk => .inl hk⟩
      · exact ⟨by omega, fun k hk => .inr hk⟩⟩

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (atom : defs["atom"]? = none) {ix : Obj}
include hd atom

/-- A query over fact types that the index holds names no other. -/
theorem strangersF_none (hx : ∀ xs, evF (.prim "theta:has_key") (.q [.q xs, ix]) = some (tv false)) :
    ∀ (d : Nat) (q : Query), (∀ k ∈ q.names, evF (.prim "theta:has_key") (.q [.a k, ix]) = some (tv true)) →
      Ans defs reg (strangersF ix d) q.obj (.q [])
  | 0, _, _ => .const hd
  | d + 1, q, h => by
    have test : ∀ x, evF (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) x =
        evF (.prim "theta:has_key") (.q [x, ix]) := fun x => by
      rw [evF_comp, evF_pair, evF_prim, prim_id]; rfl
    rcases sources q with ⟨k, rfl⟩ | ⟨as, srcs, hq, hs, below⟩
    · exact .when hd rfl (b := true) ((test _).trans (h k (List.mem_singleton_self k))) (fun _ => .const hd) nofun
    · rw [hq]
      refine .when hd rfl (b := false) ((test _).trans (hx as)) nofun fun _ => ?_
      refine .cond hd (b := false) (Den_native atom (by decide) rfl) nofun fun _ => ?_
      refine .comp hd (.comp hd (.pure hd rfl hs) (.each hd (out := fun _ => .q []) fun s hs' =>
        strangersF_none hx d s fun k hk => h k ((below s hs').2 k hk))) (.pure hd rfl ?_)
      have := prim_concat (srcs.map fun _ => ([] : List Obj))
      rw [List.map_map] at this
      refine (evF_prim _ _).trans (this.trans ?_)
      congr 2
      induction srcs with
      | nil => rfl
      | cons s ss ih => simp
end

section names
variable {ix : Obj} (hx : ∀ xs, evF (.prim "theta:has_key") (.q [.q xs, ix]) = some (tv false))
include hx

theorem names_node {d : Nat} {as : List Obj} {srcs : List (Obj × List String)}
    (hs : evF srcsF (.q as) = some (.q (srcs.map (·.1))))
    (h : ∀ s ∈ srcs, evF (namesF ix d) s.1 = some (.q (s.2.map .a))) :
    evF (namesF ix (d + 1)) (.q as) = some (.q ((srcs.flatMap (·.2)).map .a)) := by
  have ht : evF (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) (.q as) = some (tv false) := by
    rw [evF_comp, evF_pair, evF_prim, prim_id]
    exact hx as
  rw [namesF, Compare.evF_cond_tv ht]
  simp only [Bool.false_eq_true, if_false]
  rw [evF_comp, evF_comp, hs, Option.bind_some, evF_alpha, mapM_map_some _ _ (fun s => Obj.q (s.2.map .a)) srcs h,
    Option.map_some, Option.bind_some, evF_prim]
  have hc := prim_concat (srcs.map fun s => s.2.map Obj.a)
  rw [List.map_map] at hc
  refine Eq.trans hc ?_
  rw [List.map_flatMap, List.flatMap_def]

/-- The names of a query, each that an index of statements holds. -/
theorem evF_namesF : ∀ (q : Query) (d : Nat), q.depth ≤ d →
    (∀ k ∈ q.names, evF (.prim "theta:has_key") (.q [.a k, ix]) = some (tv true)) →
      evF (namesF ix d) q.obj = some (.q (q.names.map .a)) := by
  intro q
  have leaf : ∀ (k : String) (d : Nat), evF (.prim "theta:has_key") (.q [.a k, ix]) = some (tv true) →
      evF (namesF ix d) (.a k) = some (.q [.a k]) := by
    intro k d h
    have ht : evF (.comp (.prim "theta:has_key") (.pair (.prim "id") (.const ix))) (.a k) = some (tv true) := by
      rw [evF_comp, evF_pair, evF_prim, prim_id]
      exact h
    cases d <;> rw [namesF, Compare.evF_cond_tv ht] <;> rfl
  have one : ∀ (s : Query) (as : List Obj) (d : Nat), evF srcsF (.q as) = some (.q [s.obj]) →
      evF (namesF ix d) s.obj = some (.q (s.names.map .a)) →
      evF (namesF ix (d + 1)) (.q as) = some (.q (s.names.map .a)) := by
    intro s as d hs h
    have := names_node hx (srcs := [(s.obj, s.names)]) hs (by simpa using h)
    simpa using this
  have two : ∀ (l r : Query) (as : List Obj) (d : Nat), evF srcsF (.q as) = some (.q [l.obj, r.obj]) →
      evF (namesF ix d) l.obj = some (.q (l.names.map .a)) → evF (namesF ix d) r.obj = some (.q (r.names.map .a)) →
      evF (namesF ix (d + 1)) (.q as) = some (.q ((l.names ++ r.names).map .a)) := by
    intro l r as d hs h1 h2
    have := names_node hx (srcs := [(l.obj, l.names), (r.obj, r.names)]) hs (by simpa using ⟨h1, h2⟩)
    simpa using this
  induction q with
  | name k => exact fun d _ h => leaf k d (h k (List.mem_singleton_self k))
  | sel s c v ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                    exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | starts s c v ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                       exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | contains s c v ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                         exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | cmp s i j ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                    exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | startscol s i j ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                          exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | containscol s i j ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                            exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | proj s cs ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                    exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | pairwith s v ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                       exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | flat s ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                 exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | count s c ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                    exact one s _ d rfl (ih d (Nat.le_of_succ_le_succ hl) h)
  | fold f s c o ih => rintro (_ | d) hl h; · exact absurd hl (by simp [Query.depth])
                       exact one s _ d (by cases f <;> rfl) (ih d (Nat.le_of_succ_le_succ hl) h)
  | join l r cs ihl ihr =>
    rintro (_ | d) hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    exact two l r _ d rfl (ihl d hl.1 fun k hk => h k (List.mem_append_left _ hk))
      (ihr d hl.2 fun k hk => h k (List.mem_append_right _ hk))
  | joinon l r on cs ihl ihr =>
    rintro (_ | d) hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    exact two l r _ d rfl (ihl d hl.1 fun k hk => h k (List.mem_append_left _ hk))
      (ihr d hl.2 fun k hk => h k (List.mem_append_right _ hk))
  | minus l r ihl ihr =>
    rintro (_ | d) hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    exact two l r _ d rfl (ihl d hl.1 fun k hk => h k (List.mem_append_left _ hk))
      (ihr d hl.2 fun k hk => h k (List.mem_append_right _ hk))
  | union l r ihl ihr =>
    rintro (_ | d) hl h
    · exact absurd hl (by simp [Query.depth])
    simp only [Query.depth, Nat.add_le_add_iff_right, Nat.max_le] at hl
    exact two l r _ d rfl (ihl d hl.1 fun k hk => h k (List.mem_append_left _ hk))
      (ihr d hl.2 fun k hk => h k (List.mem_append_right _ hk))

end names

/-! ## The query over the store -/

/-- An index of rows finds a sequence nowhere where each row's first is a text. -/
theorem keyed_seq {L : List Row} (h : ∀ r ∈ L, ∃ k rest, r = .a k :: rest) (small : L.length < 2 ^ 62) :
    ∃ ix, evF keyedF (rowsO L) = some ix ∧ keyed (L.map .q) = ix ∧
      (∀ k, evF (.prim "theta:at_key") (.q [k, ix]) = some (rowsO (L.filter fun r => decide (r.head? = some k)))) ∧
      ∀ k, evF (.prim "theta:has_key") (.q [k, ix]) =
        some (tv !(L.filter fun r => decide (r.head? = some k)).isEmpty) := by
  obtain ⟨ix, hix, look⟩ := keyedF_find L (fun r hr => by obtain ⟨k, rest, rfl⟩ := h r hr; exact List.cons_ne_nil _ _)
    small
  refine ⟨ix, hix, ?_, look, fun k => ?_⟩
  · have : evF keyedF (rowsO L) = keyedP (.q [.n 1, .q (L.map .q)]) := by
      show (prim "id" (rowsO L)).bind (fun v => prim "theta:keyed" (.q [.n 1, v])) = _
      rw [prim_id, Option.bind_some]
      simp [prim, rowsO]
    rw [keyed, ← this, hix]; rfl
  · have := look k
    rw [evF_prim, JoinForm.prim_atKey] at this
    rw [evF_prim, JoinForm.prim_hasKey, hasKeyP, this, Option.bind_some, rowsO, someO, List.isEmpty_map]

/-- Only a name is a statement's. -/
theorem seq_unnamed (T : List (String × Plan)) (hT : T.length < 2 ^ 62) (xs : List Obj) :
    evF (.prim "theta:has_key") (.q [.q xs, keyed (T.map planO)]) = some (tv false) := by
  obtain ⟨ix, _, hk, _, hhas⟩ := keyed_seq (L := T.map fun x => [.a x.1, .a x.2.read, .a x.2.put, .a x.2.drop])
    (fun r hr => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hT)
  rw [List.map_map] at hk
  rw [show keyed (T.map planO) = ix from hk, hhas]
  congr 2
  rw [List.filter_eq_nil_iff.mpr fun r hr => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; simp]
  rfl

theorem ddS_once {α : Type} [DecidableEq α] : ∀ {xs : List α}, xs.Nodup → ddS xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    rw [ddS, ddS_once h]
    simp [hx]

section store
variable {defs : Defs} (hB : OnBase defs) (hs : defs["sqlite:query"]? = none) (reg : Reg) (T : List (String × Plan))
  (hT : T.length < 2 ^ 62)
include hB hs hT

/-- Where the app's statements read each fact type a query names, and the store answers those statements, the program
evaluates the query over what the store answered, each row once. -/
theorem evaluatedF_answers (db : Obj) (q : Query) (deep : q.depth ≤ depth) (t : String → List Row)
    (stated : ∀ k ∈ q.names, (T.lookup k).isSome = true)
    (held : ∀ k ∈ q.names, asked reg db.toV (planAt T k).read = some (rowsO (t k)).toV) {out : List Row}
    (means : q.rows (some ∘ t) = some out) (small : out.length < 2 ^ 62) :
    Ans defs reg (evaluatedF (keyed (T.map planO))) (.q [db, q.obj]) (rowsO (ddS out)) := by
  have hd := hB.coreDefs
  have hq : DedupSpec defs reg := dedupSpec hB.dedupDefs
  have hplan : ∀ k xs, evF (.prim "theta:has_key") (.q [.a k, keyed (T.map planO)]) = some (tv (T.lookup k).isSome) ∧
      evF (.prim "theta:has_key") (.q [.q xs, keyed (T.map planO)]) = some (tv false) := fun k xs =>
    ⟨by rw [evF_prim, JoinForm.prim_hasKey, (plan_find T hT k).2], seq_unnamed T hT xs⟩
  let ks := ddS q.names
  have hks : ∀ k, k ∈ ks ↔ k ∈ q.names := fun _ => mem_ddS
  have hlen : q.names.length < 2 ^ 62 := Nat.lt_of_le_of_lt (names_len q)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) deep) (by decide))
  have h1 : Ans defs reg (.comp (.prim "dedup") (.comp (namesF (keyed (T.map planO)) depth) (.sel 2))) (.q [db, q.obj])
      (.q (ks.map .a)) := by
    have hn := evF_namesF (fun xs => (hplan "" xs).2) q depth deep fun k hk => by rw [(hplan k []).1, stated k hk]
    have := Ans.dedup hd hq (.comp hd (.pure (f := .sel 2) (x := .q [db, q.obj]) hd rfl rfl)
      (.pure hd (namesF_noDedup _ _) hn)) (by simpa using hlen)
    rw [dedupL_emb beq_atoms_eq] at this
    exact this
  let L : List Row := ks.map fun k => [.a k, rowsO (t k)]
  have h2 : Ans defs reg (loadF (keyed (T.map planO))) (.q [db, .q (ks.map .a)]) (rowsO L) := by
    show Den _ _ _ _ = _
    rw [Den_loadF hB hs reg T hT db ks]
    rw [mapM_some _ (fun k => (Obj.q [.a k, rowsO (t k)]).toV) ks fun k hk => by
      rw [stated k ((hks k).mp hk), if_pos rfl, held k ((hks k).mp hk)]; rfl]
    show some (V.q (ks.map _).toArray) = _
    simp only [L, rowsO, toV_q, List.map_map]
    rfl
  obtain ⟨ix, hix, -, look, has⟩ := keyed_seq (L := L)
    (fun r hr => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩)
    (by simpa [L] using Nat.lt_of_le_of_lt (ddS_len _) hlen)
  have hat : ∀ k ∈ q.names, ∀ rs, (some ∘ t) k = some rs → At ix k rs := by
    intro k hk rs he
    obtain rfl : t k = rs := by simpa using he
    have hf : ∃ more, L.filter (fun r => decide (r.head? = some (.a k))) = [.a k, rowsO (t k)] :: more := by
      cases hc : L.filter (fun r => decide (r.head? = some (.a k))) with
      | nil => exact absurd (List.filter_eq_nil_iff.mp hc _ (List.mem_map_of_mem ((hks k).mpr hk))) (by simp)
      | cons r more =>
        have hr : r ∈ L.filter (fun r => decide (r.head? = some (.a k))) := by rw [hc]; exact List.mem_cons_self ..
        obtain ⟨hr, he⟩ := List.mem_filter.mp hr
        obtain ⟨k', _, rfl⟩ := List.mem_map.mp hr
        obtain rfl : k' = k := by simpa using he
        exact ⟨more, rfl⟩
    obtain ⟨more, hf⟩ := hf
    refine ⟨by rw [has, hf]; rfl, more.map .q, by rw [look, hf]; rfl⟩
  have hnamed : Named ix := fun xs => by
    rw [has, List.filter_eq_nil_iff.mpr fun r hr => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr; simp]
    rfl
  refine once hd hq (.comp hd (.pair hd (.pure hd rfl rfl) (.comp hd (.comp hd (.pair hd (.pure hd rfl rfl) h1) h2)
    (.pure hd rfl hix))) (evalF_run hB hnamed q depth out hat deep means)) small

/-- **A query is answered from the store.** Where the app's statements read each fact type a query names, and the store
answers those statements, app:query answers the rows the query means over what the store answered, each once. Of the
store it asks those fact types alone, each once. A fact type's name alone is answered by its statement, which gives each
row once as the store holds it once. -/
theorem queryF_answers (db : Obj) (q : Query) (deep : q.depth ≤ depth) (t : String → List Row)
    (stated : ∀ k ∈ q.names, (T.lookup k).isSome = true)
    (held : ∀ k ∈ q.names, asked reg db.toV (planAt T k).read = some (rowsO (t k)).toV)
        (once : ∀ k ∈ q.names, (t k).Nodup)
    {out : List Row} (means : q.rows (some ∘ t) = some out) (small : out.length < 2 ^ 62) :
    Ans defs reg (queryF (keyed (T.map planO))) (.q [db, q.obj]) (rowsO (ddS out)) := by
  have hd := hB.coreDefs
  have kinds : (∃ k, q = .name k) ∨ ∃ xs, q.obj = .q xs := by cases q <;> simp [Query.obj]
  rcases kinds with ⟨k, rfl⟩ | ⟨xs, hx⟩
  · have hk : k ∈ (Query.name k).names := List.mem_singleton_self k
    obtain rfl : t k = out := by simpa [Query.rows] using means
    refine .when hd rfl (b := true) (by
      show evF (.prim "theta:has_key") (.q [.a k, keyed (T.map planO)]) = _
      rw [evF_prim, JoinForm.prim_hasKey, (plan_find T hT k).2, stated k hk]) (fun _ => ?_) nofun
    rw [ddS_once (once k hk)]
    exact (Den_readF hB hs reg T hT db (stated k hk)).trans (held k hk)
  · refine .when hd rfl (b := false) (by
      show evF (.prim "theta:has_key") (.q [q.obj, keyed (T.map planO)]) = _
      rw [hx]
      exact seq_unnamed T hT xs) nofun fun _ => ?_
    have known := strangersF_none (reg := reg) hd hB.dedupDefs.atom (seq_unnamed T hT) depth q fun k hk => by
      rw [evF_prim, JoinForm.prim_hasKey, (plan_find T hT k).2, stated k hk]
    exact .cond hd (b := true) (.comp hd (.comp hd (.pure hd rfl rfl) known) (.pure hd rfl rfl))
      (fun _ => evaluatedF_answers hB hs reg T hT db q deep t stated held means small) nofun

end store

end Core.Ask
