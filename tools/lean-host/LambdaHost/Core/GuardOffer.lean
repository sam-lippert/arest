import LambdaHost.Core.GuardPlan

/- The offer asks for the first players of facts of the referenced
types. Count the distinct requests at the database boundary separately
from the number of witnesses a request can return. -/
namespace Core.Serve.Guard

def probe (k x : String) := Obj.q [.q [.a k, .n 1], .a x]

def probes (names keys xs : List String) : List Obj :=
  ((ddS keys).filter names.contains).flatMap fun k => (ddS xs).map (probe k)

private theorem selected (names keys : List String) :
    evF (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (atoms names))))) (atoms keys) =
      some (atoms (keys.filter names.contains)) := by
  let p := Form.comp (.prim "member") (.pair (.prim "id") (.const (atoms names)))
  have hp (k : String) : evF p (.a k) = some (tv (names.contains k)) := by
    unfold p
    rw [evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some, evF_const,
      Option.bind_some, Option.bind_some]
    exact member_atoms _ _
  change evF (.filter p) (.q (keys.map Obj.a)) = _
  rw [evF_filter]
  · rw [List.filter_map, atoms]
    congr 3
    apply List.filter_congr
    intro k _
    change Core.holds (evF p (.a k)) = _
    rw [hp, holds_tv]
  · intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    rw [hp]
    rfl

theorem probesF_correct (names keys xs : List String) :
    evF (probesF names) (.q [atoms keys, atoms xs]) = some (.q (probes names keys xs)) := by
  let mapped := Form.filter (.comp (.prim "member") (.pair (.prim "id") (.const (atoms names))))
  let ks := (ddS keys).filter names.contains
  let role := fun (k : String) => Obj.q [.a k, .n 1]
  let roles := Form.comp (.alpha (.pair (.prim "id") (.const (.n 1))))
    (.comp mapped (.comp (.prim "dedup") (.sel 1)))
  have hr : evF roles (.q [atoms keys, atoms xs]) = some (.q (ks.map role)) := by
    have hm : evF mapped (atoms (ddS keys)) = some (atoms ks) := selected _ _
    unfold roles
    rw [evF_comp, evF_comp, evF_comp, evF_sel, Nat.sub_self,
      List.getElem?_cons_zero, Option.bind_some, evF_prim, atoms, prim_dedup, dedupL_atoms, Option.bind_some]
    change (evF mapped (atoms (ddS keys))).bind _ = _
    rw [hm, Option.bind_some, atoms, evF_alpha, mapM_map_some _ _ role ks]
    · rfl
    · intro x _
      rw [evF_pair, evF_prim, prim_id]
      rfl
  let players := Form.comp (.prim "dedup") (.sel 2)
  have hx : evF players (.q [atoms keys, atoms xs]) = some (atoms (ddS xs)) := by
    change prim "dedup" (atoms xs) = _
    rw [atoms, prim_dedup, dedupL_atoms]
    rfl
  change evF (.comp (.prim "concat") (.comp (.alpha (.prim "distl"))
    (.comp (.prim "distr") (.pair roles players)))) _ = _
  rw [evF_comp, evF_comp, evF_comp, evF_pair, hr, Option.bind_some, hx, Option.bind_some, Option.bind_some,
    evF_prim, prim_distr, Option.bind_some, evF_alpha, List.map_map]
  let req := fun k => (ddS xs).map (probe k)
  rw [mapM_map_some _ _ (fun k => Obj.q (req k)) ks, Option.map_some, Option.bind_some, evF_prim]
  · exact prim_concat_map req ks
  · intro k _
    change prim "distl" (.q [role k, atoms (ddS xs)]) = _
    rw [atoms, prim_distl, List.map_map]
    rfl

theorem mem_probes (names keys xs : List String) (req : Obj) :
    req ∈ probes names keys xs ↔ ∃ k ∈ keys, k ∈ names ∧ ∃ x ∈ xs, probe k x = req := by
  simp only [probes, List.mem_flatMap, List.mem_map, List.mem_filter, mem_ddS, List.contains_iff_mem, and_assoc]

theorem probes_bound (names keys xs : List String) :
    (probes names keys xs).length ≤ keys.length * xs.length := by
  have size (ks : List String) :
      (ks.flatMap fun k => (ddS xs).map (probe k)).length = ks.length * (ddS xs).length := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [probes, size]
  exact Nat.mul_le_mul (Nat.le_trans (List.length_filter_le _ _) (length_ddS_le _)) (length_ddS_le _)

/-- The declarations returned for this transition may omit every other
transition and every guard that does not attach to this one. -/
def DeclaredAt (P D : List Fact) (tr : String) : Prop :=
  (∀ g, (attaches, [g, tr]) ∈ D ↔ (attaches, [g, tr]) ∈ P) ∧
  ∀ g, (attaches, [g, tr]) ∈ P → ∀ k, (references, [g, k]) ∈ D ↔ (references, [g, k]) ∈ P

private theorem declared_test (D P : List Fact) (tr : String) (event : Fact) :
    holds (groups D tr) event P = true ↔
      ∀ g, (attaches, [g, tr]) ∈ D → (∃ k, (references, [g, k]) ∈ D) ∧
        ∀ k, (references, [g, k]) ∈ D → Supported event P k := by
  rw [holds_iff, ← groups_all]
  simp only [List.mem_flatten, forall_exists_index, and_imp]
  constructor
  · rintro ⟨nonempty, ok⟩ ks h
    exact ⟨nonempty ks h, fun k hk => ok k ks h hk⟩
  · intro h
    exact ⟨fun ks hk => (h ks hk).1, fun k ks hks hk => (h ks hks).2 k hk⟩

theorem permits_of_declarations {P D : List Fact} {tr : String} (event : Fact) (h : DeclaredAt P D tr) :
    holds (groups D tr) event P = permits P tr event := by
  apply Bool.eq_iff_iff.mpr
  rw [permits, declared_test, declared_test]
  apply forall_congr'
  intro g
  rw [h.1 g]
  apply forall_congr'
  intro hg
  simp only [h.2 g hg]

/-- A read at a set of first-role probes answers exactly the requested
witnesses. The answer may be in any row order and have any multiplicities. -/
def ReadsFirst (names : List String) (reader : Form) (db : Obj) (P : List Fact) : Prop :=
  ∀ requests : List Obj, (∀ q ∈ requests, ∃ k ∈ names, ∃ x, probe k x = q) →
    ∃ ws, evF reader (.q [db, .q requests]) = some (popObj ws) ∧
      ∀ k x, Witness ws k x ↔ probe k x ∈ requests ∧ Witness P k x

private theorem probe_read {names : List String} {reader : Form} {db : Obj} {P : List Fact}
    (mapped : ∀ f ∈ P, f.1 ∈ names) (read : ReadsFirst names reader db P)
    (refs : List (List String)) (event : Fact) :
    ∃ ws, evF reader (.q [db, .q (probes names refs.flatten event.2)]) = some (popObj ws) ∧
      holds refs event ws = holds refs event P := by
  obtain ⟨ws, hr, hw⟩ := read (probes names refs.flatten event.2) (by
    intro q hq
    obtain ⟨k, _, hn, x, _, hx⟩ := (mem_probes ..).mp hq
    exact ⟨k, hn, x, hx⟩)
  refine ⟨ws, hr, frame ?_⟩
  intro k hk _ x hx
  rw [hw, and_iff_right_iff_imp]
  rintro ⟨w, hw, rfl, _⟩
  exact (mem_probes ..).mpr ⟨_, hk, mapped w hw, x, hx, rfl⟩

private theorem flatten_groups (refs : List (List String)) :
    prim "concat" (.q (refs.map atoms)) = some (atoms refs.flatten) := by
  unfold atoms
  simpa only [List.map_map, Function.comp_def, List.map_flatten] using
    prim_concat (refs.map (fun ks => ks.map Obj.a))

/-- The role probe takes the supplied players of precisely one event.
The offer tests the same guards as replay on that event. -/
theorem offerWith_correct (names : List String) (reader : Form) (db : Obj) (P D : List Fact)
    (tr : String) (event : Fact) (mapped : ∀ f ∈ P, f.1 ∈ names)
    (decl : DeclaredAt P D tr) (read : ReadsFirst names reader db P) :
    evF (offerWith names reader) (.q [db, popObj D, .a tr, event.obj]) = some (tv (permits P tr event)) := by
  let refs := groups D tr
  let input := Obj.q [db, popObj D, .a tr, event.obj]
  let prepared := Obj.q [db, .q (refs.map atoms), event.obj]
  let select := Form.comp groupsF (.pair (.sel 2) (.sel 3))
  let lookup := Form.comp (probesF names)
    (.pair (.comp (.prim "concat") (.sel 2)) (.comp (.prim "tl") (.sel 3)))
  let rows := Form.comp reader (.pair (.sel 1) lookup)
  let answer := Form.comp holdsF (listF [.sel 2, .sel 3, rows])
  have hs : evF select input = some (.q (refs.map atoms)) := by
    unfold select
    rw [evF_comp]
    exact groupsF_correct D tr
  have hp : evF (listF [.sel 1, select, .sel 4]) input = some prepared := by
    rw [evF_listF]
    simp only [List.mapM_cons, hs]
    rfl
  change evF (.comp (.cond (.comp (.prim "null") (.sel 2)) (.const T) answer)
    (listF [.sel 1, select, .sel 4])) input = _
  rw [evF_comp, hp, Option.bind_some, ← permits_of_declarations event decl]
  change evF _ prepared = some (tv (holds refs event P))
  have hn : evF (.comp (.prim "null") (.sel 2)) prepared = some (tv refs.isEmpty) := by
    change prim "null" (.q (refs.map atoms)) = _
    rw [prim_null, List.isEmpty_map]
  by_cases h : refs = []
  · rw [h] at hn
    rw [evF_cond_T _ _ _ _ hn, h, unguarded]
    rfl
  have hne : refs.isEmpty = false := by simp [h]
  rw [hne] at hn
  rw [evF_cond_F _ _ _ _ hn]
  obtain ⟨ws, hw, he⟩ := probe_read mapped read refs event
  have hl : evF lookup prepared = some (.q (probes names refs.flatten event.2)) := by
    have hc : evF (.comp (.prim "concat") (.sel 2)) prepared = some (atoms refs.flatten) := flatten_groups refs
    have ht : evF (.comp (.prim "tl") (.sel 3)) prepared = some (atoms event.2) :=
      prim_tl (.a event.1) (event.2.map Obj.a)
    unfold lookup
    rw [evF_comp, evF_pair, hc, Option.bind_some, ht, Option.bind_some, Option.bind_some, probesF_correct]
  have hr : evF rows prepared = some (popObj ws) := by
    unfold rows
    rw [evF_comp, evF_pair, hl]
    exact hw
  have ha : evF (listF [.sel 2, .sel 3, rows]) prepared = some (.q [.q (refs.map atoms), event.obj, popObj ws]) := by
    rw [evF_listF]
    simp only [List.mapM_cons, hr]
    rfl
  unfold answer
  rw [evF_comp, ha, Option.bind_some, holdsF_correct, he]

structure OfferCorrect : Prop where
  requested : ∀ names keys xs, evF (probesF names) (.q [atoms keys, atoms xs]) = some (.q (probes names keys xs))
  membership : ∀ names keys xs req,
    req ∈ probes names keys xs ↔ ∃ k ∈ keys, k ∈ names ∧ ∃ x ∈ xs, probe k x = req
  bound : ∀ names keys xs : List String, (probes names keys xs).length ≤ keys.length * xs.length
  emitted : ∀ names, offeredF names = offerWith names (.prim "app:roles")
  agreement : ∀ (names : List String) reader db (P D : List Fact) tr (event : Fact),
    (∀ f ∈ P, f.1 ∈ names) → DeclaredAt P D tr → ReadsFirst names reader db P →
    evF (offerWith names reader) (.q [db, popObj D, .a tr, event.obj]) = some (tv (permits P tr event))

theorem offerCorrect : OfferCorrect where
  requested := probesF_correct
  membership := mem_probes
  bound := probes_bound
  emitted := fun _ => rfl
  agreement := offerWith_correct

end Core.Serve.Guard
