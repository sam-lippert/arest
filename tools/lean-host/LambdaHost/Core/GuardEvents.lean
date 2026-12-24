import LambdaHost.Core.GuardPlan

/- The event filter of a machine can fetch witnesses by the
referenced fact types while testing each event separately. -/
namespace Core.Serve.Guard

/-- An index of a population by fact type, one row per tagged fact. -/
def Indexed (ix : Obj) (P : List Fact) : Prop :=
  ∀ k, evF (.prim "theta:at_key") (.q [.a k, ix]) = some (popObj (sliceOf P k))

theorem indexed (P : List Fact) (hn : P.length < 2 ^ 62) :
    ∃ ix, evF (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))) (popObj P) = some ix ∧
      Indexed ix P := by
  obtain ⟨ix, hi, hk⟩ := Keyed.keyed_find (P.map Fact.obj) (by
    intro r hr
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, rfl⟩) (by simpa using hn)
  refine ⟨ix, hi, fun k => ?_⟩
  rw [evF_prim, JoinForm.prim_atKey, (hk (.a k)).1, List.filter_map]
  rfl

private def fetched (P : List Fact) (ks : List String) : List Fact :=
  (ddS ks).flatMap (sliceOf P)

private theorem fetch_frame (P : List Fact) (refs : List (List String)) (event : Fact) :
    holds refs event (fetched P refs.flatten) = holds refs event P := by
  apply frame
  intro k hk _ x _
  constructor
  · rintro ⟨w, hw, hwk, hwx⟩
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hw
    exact ⟨w, (List.mem_filter.mp h).1, hwk, hwx⟩
  · rintro ⟨w, hw, hwk, hwx⟩
    refine ⟨w, List.mem_flatMap.mpr ⟨k, mem_ddS.mpr hk, ?_⟩, hwk, hwx⟩
    exact List.mem_filter.mpr ⟨hw, by simp [hwk]⟩

private theorem groups_slice (P : List Fact) (tr : String) :
    groups (sliceOf P attaches ++ sliceOf P references) tr = groups P tr := by
  have same (k : String) : ofType (sliceOf P k) k = ofType P k := by
    simp [ofType, sliceOf, List.filter_filter]
  have other (k j : String) (h : k ≠ j) : ofType (sliceOf P k) j = [] := by
    simp only [ofType, sliceOf, List.filter_filter]
    have e : (P.filter fun w => (w.1 == j) && (w.1 == k)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w _
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact fun ⟨a, b⟩ => h (b.symm.trans a)
    rw [e]
    rfl
  simp only [groups, ofType_append, same, other attaches references (by decide),
    other references attaches (by decide), List.append_nil, List.nil_append]

/- Names for subexpressions of eventsF. The final proof checks these
by definitional equality against the emitted form. -/
private def fetchF : Form :=
  .comp (.prim "concat") (.comp (.alpha (.prim "theta:at_key"))
    (.comp (.prim "distr") (.pair (.comp (.prim "dedup") (.sel 2)) (.sel 1))))

private theorem fetchF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (ks : List String) :
    evF fetchF (.q [ix, atoms ks]) = some (popObj (fetched P ks)) := by
  have hd : evF (.comp (.prim "dedup") (.sel 2)) (.q [ix, atoms ks]) =
      some (.q ((ddS ks).map Obj.a)) := by
    change prim "dedup" (.q (ks.map Obj.a)) = _
    rw [prim_dedup, dedupL_atoms]
  rw [fetchF, evF_comp, evF_comp, evF_comp, evF_pair, hd, Option.bind_some,
    show evF (.sel 1) (.q [ix, atoms ks]) = some ix from rfl,
    Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some, evF_alpha, List.map_map, Function.comp_def,
    mapM_map_some _ _ (fun k => popObj (sliceOf P k)) _ (fun k _ => hi k),
    Option.map_some, Option.bind_some, evF_prim]
  simp only [popObj, fetched, List.map_flatMap]
  exact prim_concat_map (fun k => (sliceOf P k).map Fact.obj) _

private def testF : Form :=
  .comp holdsF (listF [.comp (.sel 1) (.sel 1), .sel 2, .comp (.sel 2) (.sel 1)])

private def withRefs (refs : List (List String)) (ws : List Fact) (e : Fact) : Obj :=
  .q [.q [.q (refs.map atoms), popObj ws], e.obj]

private theorem testF_correct (refs : List (List String)) (P : List Fact) (e : Fact) :
    evF testF (withRefs refs (fetched P refs.flatten) e) = some (tv (holds refs e P)) := by
  rw [← fetch_frame P refs e]
  exact holdsF_correct refs e _

private theorem event_filter (refs : List (List String)) (P events : List Fact) :
    evF (.comp (.alpha (.sel 2)) (.filter testF))
      (.q (events.map (withRefs refs (fetched P refs.flatten)))) =
      some (popObj (events.filter fun e => holds refs e P)) := by
  rw [evF_comp, evF_filter _ _ (by
    intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    rw [testF_correct]
    rfl), List.filter_map, Option.bind_some, evF_alpha]
  have eq : (fun y => Core.holds (evF testF y)) ∘ withRefs refs (fetched P refs.flatten) =
      (fun e => holds refs e P) := by
    funext e
    rw [Function.comp_apply, testF_correct, holds_tv]
  rw [eq, mapM_map_some _ _ Fact.obj _ (fun _ _ => by rfl)]
  rfl

private def readyF : Form :=
  let witnesses := Form.comp fetchF (.pair (.sel 1) (.comp (.prim "concat") (.sel 2)))
  let tagged := Form.comp (.prim "distl") (.pair (.pair (.sel 2) witnesses) (.sel 3))
  .cond (.comp (.prim "null") (.sel 2)) (.sel 3)
    (.comp (.alpha (.sel 2)) (.comp (.filter testF) tagged))

private theorem readyF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P)
    (refs : List (List String)) (events : List Fact) :
    evF readyF (.q [ix, .q (refs.map atoms), popObj events]) =
      some (popObj (events.filter fun e => holds refs e P)) := by
  cases refs with
  | nil =>
    rw [readyF, evF_cond_T _ _ _ _ (by rfl)]
    rw [List.filter_eq_self.mpr (fun e _ => unguarded e P)]
    rfl
  | cons g gs =>
    let refs := g :: gs
    let x := Obj.q [ix, .q (refs.map atoms), popObj events]
    have hflat : evF (.comp (.prim "concat") (.sel 2)) x = some (atoms refs.flatten) := by
      change prim "concat" (.q (refs.map atoms)) = _
      unfold atoms
      simpa only [List.map_map, Function.comp_def, List.map_flatten] using
        prim_concat (refs.map (fun ks => ks.map Obj.a))
    have hfetch : evF (.comp fetchF (.pair (.sel 1) (.comp (.prim "concat") (.sel 2)))) x =
        some (popObj (fetched P refs.flatten)) := by
      rw [evF_comp, evF_pair, show evF (.sel 1) x = some ix from rfl, Option.bind_some,
        hflat, Option.bind_some, Option.bind_some, fetchF_correct hi]
    rw [readyF, evF_cond_F _ _ _ _ (by rfl), evF_comp, evF_comp, evF_comp, evF_pair, evF_pair,
      show evF (.sel 2) x = some (.q (refs.map atoms)) from rfl, Option.bind_some, hfetch,
      Option.bind_some, Option.bind_some, show evF (.sel 3) x = some (popObj events) from rfl,
      Option.bind_some, Option.bind_some, evF_prim]
    have hd : prim "distl" (.q [.q [.q (refs.map atoms), popObj (fetched P refs.flatten)], popObj events]) =
        some (.q (events.map (withRefs refs (fetched P refs.flatten)))) := by
      unfold popObj
      rw [prim_distl, List.map_map]
      rfl
    rw [hd, Option.bind_some]
    exact event_filter refs P events

private def byType (k : String) : Form :=
  .comp (.prim "theta:at_key") (.pair (.const (.a k)) (.prim "id"))

private def byTransition (tr : String) : Form :=
  let declarations := Form.comp (.prim "concat") (.pair (byType attaches) (byType references))
  .comp groupsF (.pair declarations (.const (.a tr)))

private theorem byType_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (k : String) :
    evF (byType k) ix = some (popObj (sliceOf P k)) := by
  rw [byType, evF_comp, evF_pair, evF_const, Option.bind_some, evF_prim, prim_id,
    Option.bind_some, Option.bind_some, hi]

private theorem byTransition_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (tr : String) :
    evF (byTransition tr) ix = some (.q ((groups P tr).map atoms)) := by
  have join : prim "concat" (.q [popObj (sliceOf P attaches), popObj (sliceOf P references)]) =
      some (popObj (sliceOf P attaches ++ sliceOf P references)) := by
    rw [popObj, popObj, popObj, List.map_append, prim_concat2]
  rw [byTransition, evF_comp, evF_pair, evF_comp, evF_pair, byType_correct hi, Option.bind_some,
    byType_correct hi, Option.bind_some, Option.bind_some, evF_prim, join, Option.bind_some,
    evF_const, Option.bind_some, Option.bind_some, groupsF_correct, groups_slice]

/-- Given the indexed population, the emitted form keeps exactly the
permitted events in their original order. -/
theorem permittedF_correct {P : List Fact} {ix : Obj} (hi : Indexed ix P) (tr : String) (events : List Fact) :
    evF (permittedF tr) (.q [ix, popObj events]) = some (popObj (events.filter (permits P tr))) := by
  change evF (.comp readyF (listF [.sel 1, .comp (byTransition tr) (.sel 1), .sel 2])) (.q [ix, popObj events]) = _
  have prep : evF (listF [.sel 1, .comp (byTransition tr) (.sel 1), .sel 2]) (.q [ix, popObj events]) =
      some (.q [ix, .q ((groups P tr).map atoms), popObj events]) := by
    have first : evF (.sel 1) (.q [ix, popObj events]) = some ix := rfl
    have second : evF (.sel 2) (.q [ix, popObj events]) = some (popObj events) := rfl
    simp only [evF_listF, List.mapM_cons, evF_comp, first, second, Option.bind_some, byTransition_correct hi]
    rfl
  rw [evF_comp, prep, Option.bind_some]
  exact readyF_correct hi (groups P tr) events

/-- The index a move is judged over meets the lookup contract up to the
existing bound on the size of a keyed population. -/
theorem keyed_events (P events : List Fact) (hn : P.length < 2 ^ 62) (tr : String) :
    evF (.comp (permittedF tr) (.pair (.comp (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))) (.sel 1))
      (.sel 2))) (.q [popObj P, popObj events]) = some (popObj (events.filter (permits P tr))) := by
  obtain ⟨ix, hi, hx⟩ := indexed P hn
  rw [evF_comp, evF_pair, evF_comp, show evF (.sel 1) (.q [popObj P, popObj events]) = some (popObj P) from rfl,
    Option.bind_some, hi, Option.bind_some, show evF (.sel 2) (.q [popObj P, popObj events]) = some (popObj events) from rfl,
    Option.bind_some, Option.bind_some, permittedF_correct hx]

structure EventsCorrect : Prop where
  lookup : ∀ {P ix}, Indexed ix P → ∀ tr events,
    evF (permittedF tr) (.q [ix, popObj events]) = some (popObj (events.filter (permits P tr)))
  emitted : ∀ (P events : List Fact), P.length < 2 ^ 62 → ∀ tr,
    evF (.comp (permittedF tr) (.pair (.comp (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))) (.sel 1))
      (.sel 2))) (.q [popObj P, popObj events]) = some (popObj (events.filter (permits P tr)))

theorem eventsCorrect : EventsCorrect := ⟨permittedF_correct, keyed_events⟩

end Core.Serve.Guard
