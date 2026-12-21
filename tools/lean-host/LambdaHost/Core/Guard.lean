import LambdaHost.Core.Local

/- The guard test is shared by event replay and command selection. A guard
names required fact types. Each one must name the event itself or have a
witness whose first player participates in this event. -/
namespace Core.Serve.Guard

private def relevant (event : Fact) (w : Fact) : Bool :=
  w.2.head?.any event.2.contains

private def available (event : Fact) (witnesses : List Fact) : List String :=
  event.1 :: (witnesses.filter (relevant event)).map Prod.fst

/-- Every guard must have references. Every reference must be supported.
No guards impose no conditions. -/
def holds (refs : List (List String)) (event : Fact) (witnesses : List Fact) : Bool :=
  let keys := available event witnesses
  !refs.any List.isEmpty && !refs.flatten.any (fun k => !keys.contains k)

/-- On ⟨event players, witness⟩. A witness with no player never matches. -/
private def relevantF : Form :=
  .cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 2))) (.const F)
    (.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 2)) (.sel 1)))

/-- On ⟨event, witnesses⟩. Collect the supported names once for all guards. -/
private def availableF : Form :=
  let rows := Form.comp (.prim "distl") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2))
  let keys := Form.comp (.alpha (.comp (.sel 1) (.sel 2))) (.comp (.filter relevantF) rows)
  .comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 1)) keys)

/-- On ⟨lists of references, tagged event, tagged witnesses⟩. Check empty
groups separately, since flattening alone loses an unsupported guard. -/
def holdsF : Form :=
  let nonempty := Form.comp (.prim "null") (.comp (.filter (.prim "null")) (.sel 1))
  let pairs := Form.comp (.prim "distr") (.pair (.comp (.prim "concat") (.sel 1))
    (.comp availableF (.pair (.sel 2) (.sel 3))))
  let supported := Form.comp (.prim "null") (.comp (.filter (.comp (.prim "not") (.prim "member"))) pairs)
  .comp (.prim "and") (.pair nonempty supported)

private theorem filterMapped {α : Type} (xs : List α) (encode : α → Obj) (p : Form) (q : α → Bool)
    (test : ∀ x, evF p (encode x) = some (tv (q x))) :
    evF (.filter p) (.q (xs.map encode)) = some (.q ((xs.filter q).map encode)) := by
  rw [evF_filter _ _ (by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    rw [test]
    rfl), List.filter_map]
  have h : (fun y => Core.holds (evF p y)) ∘ encode = q := by
    funext x
    rw [Function.comp_apply, test, holds_tv]
  rw [h]

private def paired (event w : Fact) : Obj := .q [atoms event.2, w.obj]

private theorem relevantF_correct (event w : Fact) :
    evF relevantF (paired event w) = some (tv (relevant event w)) := by
  obtain ⟨k, xs⟩ := w
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [relevantF, evF_cond_F _ _ _ _ (by rfl)]
    exact member_atoms x event.2

private theorem availableF_correct (event : Fact) (ws : List Fact) :
    evF availableF (.q [event.obj, popObj ws]) = some (atoms (available event ws)) := by
  have pairs : evF (.comp (.prim "distl") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2)))
      (.q [event.obj, popObj ws]) = some (.q (ws.map (paired event))) := by
    change prim "distl" (.q [atoms event.2, .q (ws.map Fact.obj)]) = _
    rw [prim_distl, List.map_map]
    rfl
  rw [availableF, evF_comp, evF_pair]
  rw [show evF (.comp (.sel 1) (.sel 1)) (.q [event.obj, popObj ws]) = some (.a event.1) from rfl]
  rw [Option.bind_some, evF_comp, evF_comp, pairs, Option.bind_some,
    filterMapped _ _ _ _ (relevantF_correct event), Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some _ (fun w => Obj.a w.1) _ (fun _ _ => by rfl), Option.map_some, Option.bind_some,
    Option.bind_some, evF_prim, prim_apndl]
  simp only [atoms, available, List.map_cons, List.map_map, Function.comp_def]

private theorem refs_flatten (refs : List (List String)) :
    prim "concat" (.q (refs.map atoms)) = some (atoms refs.flatten) := by
  unfold atoms
  simpa only [List.map_map, Function.comp_def, List.map_flatten] using
    prim_concat (refs.map (fun ks => ks.map Obj.a))

private theorem nonempty_correct (refs : List (List String)) :
    evF (.comp (.prim "null") (.filter (.prim "null"))) (.q (refs.map atoms)) =
      some (tv (!refs.any List.isEmpty)) := by
  have h : ∀ ks, evF (.prim "null") (atoms ks) = some (tv ks.isEmpty) := by
    intro ks
    simp only [evF_prim, atoms, prim_null, List.isEmpty_map]
  rw [evF_comp, filterMapped _ _ _ _ h, Option.bind_some, evF_prim, prim_null,
    List.isEmpty_map, isEmpty_filter]

private theorem supported_correct (ks keys : List String) :
    evF (.comp (.prim "null") (.comp (.filter (.comp (.prim "not") (.prim "member"))) (.prim "distr")))
      (.q [atoms ks, atoms keys]) =
      some (tv (!ks.any (fun k => !keys.contains k))) := by
  let enc := fun k => Obj.q [.a k, atoms keys]
  have h : ∀ k, evF (.comp (.prim "not") (.prim "member")) (enc k) =
      some (tv (!keys.contains k)) := by
    intro k
    have hm : evF (.prim "member") (enc k) = some (tv (keys.contains k)) := member_atoms k keys
    rw [evF_comp, hm, Option.bind_some, evF_prim, prim_not]
  have hd : evF (.prim "distr") (.q [atoms ks, atoms keys]) = some (.q (ks.map enc)) := by
    rw [evF_prim, atoms, prim_distr, List.map_map]
    rfl
  rw [evF_comp, evF_comp, hd, Option.bind_some,
    filterMapped ks enc _ _ h, Option.bind_some, evF_prim, prim_null, List.isEmpty_map, isEmpty_filter]

/-- Correct for every witness population, including facts with no players. -/
theorem holdsF_correct (refs : List (List String)) (event : Fact) (ws : List Fact) :
    evF holdsF (.q [.q (refs.map atoms), event.obj, popObj ws]) = some (tv (holds refs event ws)) := by
  rw [holdsF, evF_comp, evF_pair]
  let x := Obj.q [.q (refs.map atoms), event.obj, popObj ws]
  have p : evF (.comp (.prim "null") (.comp (.filter (.prim "null")) (.sel 1))) x =
      some (tv (!refs.any List.isEmpty)) := nonempty_correct refs
  have q : evF (.comp (.prim "concat") (.sel 1)) x = some (atoms refs.flatten) := refs_flatten refs
  have r : evF (.comp availableF (.pair (.sel 2) (.sel 3))) x =
      some (atoms (available event ws)) := availableF_correct event ws
  rw [p, Option.bind_some, evF_comp, evF_comp, evF_comp, evF_pair, q, Option.bind_some, r,
    Option.bind_some, Option.bind_some]
  have supp := supported_correct refs.flatten (available event ws)
  rw [evF_comp, evF_comp] at supp
  rw [supp, Option.bind_some, Option.bind_some, evF_prim, prim_and]
  rfl

/-- A witness is identified by the referenced type and its first player.
The rest of the row does not affect this test. -/
def Witness (ws : List Fact) (k x : String) : Prop :=
  ∃ w ∈ ws, w.1 = k ∧ w.2.head? = some x

def Supported (event : Fact) (ws : List Fact) (k : String) : Prop :=
  k = event.1 ∨ ∃ x ∈ event.2, Witness ws k x

private theorem available_iff (event : Fact) (ws : List Fact) (k : String) :
    k ∈ available event ws ↔ Supported event ws k := by
  rw [available, List.mem_cons, Supported]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨w, hw, hk⟩ := List.mem_map.mp h
    obtain ⟨hw, hm⟩ := List.mem_filter.mp hw
    unfold relevant at hm
    cases he : w.2.head? with
    | none => simp [he] at hm
    | some x =>
      exact ⟨x, by simpa [he] using hm, w, hw, hk, he⟩
  · rintro ⟨x, hx, w, hw, hk, he⟩
    exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp [relevant, he, hx]⟩, hk⟩

/-- Every declared guard has at least one reference and all its references
have support, either from the event or from its players' witnesses. -/
theorem holds_iff (refs : List (List String)) (event : Fact) (ws : List Fact) :
    holds refs event ws = true ↔
      (∀ g ∈ refs, g ≠ []) ∧ ∀ k ∈ refs.flatten, Supported event ws k := by
  simp only [holds, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.not_eq_false, Bool.not_eq_true, List.isEmpty_eq_false_iff, List.contains_iff_mem, available_iff]

theorem unguarded (event : Fact) (ws : List Fact) : holds [] event ws = true := rfl

theorem empty_guard {refs : List (List String)} (event : Fact) (ws : List Fact) (h : [] ∈ refs) :
    holds refs event ws = false := by
  apply Bool.eq_false_iff.mpr
  exact fun yes => ((holds_iff ..).mp yes).1 [] h rfl

theorem missing {refs : List (List String)} {event : Fact} {ws : List Fact} {k : String}
    (hk : k ∈ refs.flatten) (hne : k ≠ event.1) (hn : ∀ x ∈ event.2, ¬ Witness ws k x) :
    holds refs event ws = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x, hx, hw⟩ := (((holds_iff ..).mp yes).2 k hk).resolve_left hne
  exact hn x hx hw

/-- Changes outside the referenced types and event players have no effect.
This includes changes in witness multiplicity that preserve existence. -/
theorem frame {refs : List (List String)} {event : Fact} {P Q : List Fact}
    (agree : ∀ k ∈ refs.flatten, k ≠ event.1 → ∀ x ∈ event.2, Witness P k x ↔ Witness Q k x) :
    holds refs event P = holds refs event Q := by
  apply Bool.eq_iff_iff.mpr
  rw [holds_iff, holds_iff]
  refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
  by_cases hne : k = event.1
  · exact iff_of_true (Or.inl hne) (Or.inl hne)
  refine or_congr_right (exists_congr fun x => and_congr_right fun hx => ?_)
  exact agree k hk hne x hx

theorem perm {refs refs' : List (List String)} {P Q : List Fact} (event : Fact)
    (hr : refs.Perm refs') (hw : P.Perm Q) : holds refs event P = holds refs' event Q := by
  have hm : ∀ k, k ∈ refs.flatten ↔ k ∈ refs'.flatten := by
    intro k
    simp only [List.mem_flatten, hr.mem_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [holds_iff, Supported, Witness, hr.mem_iff, hw.mem_iff, hm]

/-- Changing reference order inside a guard is immaterial as well. -/
theorem perm_group (before after : List (List String)) {g g' : List String}
    (h : g.Perm g') (event : Fact) (ws : List Fact) :
    holds (before ++ g :: after) event ws = holds (before ++ g' :: after) event ws := by
  apply Bool.eq_iff_iff.mpr
  have he : (g = []) ↔ (g' = []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length_eq]
  simp only [holds_iff, List.mem_append, List.mem_cons, List.flatten_append, List.flatten_cons,
    h.mem_iff, or_imp, forall_and, forall_eq, ne_eq, he]

structure Correct : Prop where
  form : ∀ refs event ws,
    evF holdsF (.q [.q (refs.map atoms), event.obj, popObj ws]) = some (tv (holds refs event ws))
  semantics : ∀ refs event ws, holds refs event ws = true ↔
    (∀ g ∈ refs, g ≠ []) ∧ ∀ k ∈ refs.flatten, Supported event ws k
  unguarded : ∀ event ws, holds [] event ws = true
  empty : ∀ {refs} event ws, [] ∈ refs → holds refs event ws = false
  missing : ∀ {refs : List (List String)} {event : Fact} {ws k},
    k ∈ refs.flatten → k ≠ event.1 → (∀ x ∈ event.2, ¬ Witness ws k x) → holds refs event ws = false
  perm : ∀ {refs refs' : List (List String)} {P Q : List Fact} event,
    refs.Perm refs' → P.Perm Q → holds refs event P = holds refs' event Q
  group : ∀ before after {g g' : List String}, g.Perm g' → ∀ event ws,
    holds (before ++ g :: after) event ws = holds (before ++ g' :: after) event ws
  frame : ∀ {refs : List (List String)} {event : Fact} {P Q},
    (∀ k ∈ refs.flatten, k ≠ event.1 → ∀ x ∈ event.2, Witness P k x ↔ Witness Q k x) →
    holds refs event P = holds refs event Q

theorem correct : Correct :=
  ⟨holdsF_correct, holds_iff, unguarded, empty_guard, missing, perm, perm_group, frame⟩

end Core.Serve.Guard
