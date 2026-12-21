import LambdaHost.Core.GuardOffer

/- The declaration read follows role two to the guards attached to the
requested transitions, then role one to each guard's references. Both
reads return complete binary facts in their primary role order. -/
namespace Core.Serve.Guard

abbrev Edges := List (String × String)

def tagged (k : String) (es : Edges) : List Fact :=
  es.map fun (g, v) => (k, [g, v])

def roleProbes (k : String) (i : Nat) (xs : List String) : List Obj :=
  xs.map fun x => .q [.q [.a k, .n i], .a x]

def guardIds (es : Edges) := ddS (es.map Prod.fst)

/-- Only the two addressed relations are required from the role reader.
Rows can arrive in either order and repeated witnesses are harmless. -/
structure ReadsGuards (names : List String) (reader : Form) (db : Obj) (P : List Fact) : Prop where
  transitions : attaches ∈ names → ∀ ts : List String, ∃ es : Edges,
    evF reader (.q [db, .q (roleProbes attaches 2 ts)]) = some (popObj (tagged attaches es)) ∧
      ∀ g t, (g, t) ∈ es ↔ (attaches, [g, t]) ∈ P ∧ t ∈ ts
  guards : references ∈ names → ∀ gs : List String, ∃ rs : Edges,
    evF reader (.q [db, .q (roleProbes references 1 gs)]) = some (popObj (tagged references rs)) ∧
      ∀ g k, (g, k) ∈ rs ↔ (references, [g, k]) ∈ P ∧ g ∈ gs

def atRole (k : String) (i : Nat) (ids : Form) : Form :=
  .comp (.prim "distl") (.pair (.pair (.const (.a k)) (.const (.n i))) ids)

def guardIdsF : Form :=
  .comp (.prim "dedup") (.comp (.alpha (.sel 2)) (.sel 2))

private theorem atRole_correct (k : String) (i : Nat) {ids : Form} {x : Obj} {xs : List String}
    (h : evF ids x = some (atoms xs)) :
    evF (atRole k i ids) x = some (.q (roleProbes k i xs)) := by
  rw [atRole, evF_comp, evF_pair, evF_pair, evF_const, Option.bind_some, evF_const, Option.bind_some,
    Option.bind_some, h, Option.bind_some, Option.bind_some, evF_prim, atoms, prim_distl, List.map_map]
  rfl

private theorem guardIdsF_correct (db : Obj) (es : Edges) :
    evF guardIdsF (.q [db, popObj (tagged attaches es)]) = some (atoms (guardIds es)) := by
  rw [guardIdsF, evF_comp, evF_comp]
  change ((some (popObj (tagged attaches es))).bind (evF (.alpha (.sel 2)))).bind _ = _
  rw [Option.bind_some, popObj, tagged, List.map_map, evF_alpha,
    mapM_map_some _ _ (fun p : String × String => Obj.a p.1) es]
  · rw [Option.map_some, Option.bind_some, evF_prim, prim_dedup]
    rw [show (fun p : String × String => Obj.a p.1) = Obj.a ∘ Prod.fst from rfl, ← List.map_map]
    rw [dedupL_atoms]
    rfl
  · rintro ⟨g, t⟩ _
    rfl

/-- The first query submits one role probe per supplied transition. -/
theorem transition_probes (db : Obj) (ts : List String) :
    evF (atRole attaches 2 (.sel 2)) (.q [db, atoms ts]) =
      some (.q (roleProbes attaches 2 ts)) ∧ (roleProbes attaches 2 ts).length = ts.length := by
  exact ⟨atRole_correct _ _ (by rfl), List.length_map _⟩

/-- The second submits at most one role probe per attachment row. -/
theorem reference_probes (db : Obj) (es : Edges) :
    evF (atRole references 1 guardIdsF) (.q [db, popObj (tagged attaches es)]) =
      some (.q (roleProbes references 1 (guardIds es))) ∧
      (roleProbes references 1 (guardIds es)).length ≤ es.length := by
  refine ⟨atRole_correct _ _ (guardIdsF_correct _ _), ?_⟩
  rw [roleProbes, List.length_map, guardIds]
  simpa only [List.length_map] using length_ddS_le (es.map Prod.fst)

private theorem covered {P : List Fact} {ts : List String} {es rs : Edges}
    (ha : ∀ g t, (g, t) ∈ es ↔ (attaches, [g, t]) ∈ P ∧ t ∈ ts)
    (hr : ∀ g k, (g, k) ∈ rs ↔ (references, [g, k]) ∈ P ∧ g ∈ guardIds es)
    (t : String) (ht : t ∈ ts) :
    DeclaredAt P (tagged attaches es ++ tagged references rs) t := by
  have ne : attaches ≠ references := by decide
  have mem (s k x y : String) (ps : Edges) :
      (s, [x, y]) ∈ tagged k ps ↔ k = s ∧ (x, y) ∈ ps := by
    simp only [tagged, List.mem_map, Prod.exists, Prod.mk.injEq, List.cons.injEq]
    constructor
    · rintro ⟨a, b, hab, hs, rfl, rfl, _⟩
      exact ⟨hs, hab⟩
    · rintro ⟨rfl, h⟩
      exact ⟨x, y, h, rfl, rfl, rfl, trivial⟩
  constructor
  · intro g
    simp only [List.mem_append, mem, Ne.symm ne, ha, ht]
    simp
  · intro g hg k
    have haveG : g ∈ guardIds es :=
      mem_ddS.mpr (List.mem_map.mpr ⟨(g, t), (ha _ _).mpr ⟨hg, ht⟩, rfl⟩)
    simp [mem, ne, hr, haveG]

private def readRole (reader : Form) (args : Form) :=
  Form.comp reader (.pair (.sel 1) args)

private theorem readRole_correct {reader args : Form} {db rest : Obj} {qs : List Obj} {facts : List Fact}
    (h : evF args (.q [db, rest]) = some (.q qs))
    (read : evF reader (.q [db, .q qs]) = some (popObj facts)) :
    evF (readRole reader args) (.q [db, rest]) = some (popObj facts) := by
  rw [readRole, evF_comp, evF_pair, h]
  exact read

private theorem combine {reader : Form} {db : Obj} {ts : List String} {es rs : Edges}
    (first : evF reader (.q [db, .q (roleProbes attaches 2 ts)]) = some (popObj (tagged attaches es)))
    (second : evF reader (.q [db, .q (roleProbes references 1 (guardIds es))]) =
      some (popObj (tagged references rs))) :
    evF (.comp (.comp (.prim "concat") (.pair (.sel 2) (readRole reader (atRole references 1 guardIdsF))))
      (.pair (.sel 1) (readRole reader (atRole attaches 2 (.sel 2))))) (.q [db, atoms ts]) =
      some (popObj (tagged attaches es ++ tagged references rs)) := by
  have ha := readRole_correct (transition_probes db ts).1 first
  have hr := readRole_correct (reference_probes db es).1 second
  rw [evF_comp, evF_pair, ha, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, Option.bind_some,
    Option.bind_some, evF_comp, evF_pair, hr]
  change prim "concat" (.q [popObj (tagged attaches es), popObj (tagged references rs)]) = _
  rw [popObj, popObj, prim_concat2, popObj, List.map_append]

/-- The read is complete for each requested transition. An absent
relation contributes no rows, including when a guard has no references. -/
theorem declarationsWith_correct (names : List String) (reader : Form) (db : Obj) (P : List Fact)
    (ts : List String) (mapped : ∀ f ∈ P, f.1 ∈ names) (read : ReadsGuards names reader db P) :
    ∃ D, evF (declarationsWith names reader) (.q [db, atoms ts]) = some (popObj D) ∧
      ∀ t ∈ ts, DeclaredAt P D t := by
  unfold declarationsWith
  split
  · rename_i hn
    have absent (g t : String) : (attaches, [g, t]) ∉ P := by
      intro h
      have hm : attaches ∈ names := mapped _ h
      simp [hm] at hn
    exact ⟨[], rfl, fun t _ => ⟨fun g => by simp [absent], fun g hg => False.elim (absent g t hg)⟩⟩
  rename_i ha
  have ha' : attaches ∈ names := by simpa using ha
  obtain ⟨es, first, hea⟩ := read.transitions ha' ts
  dsimp only
  split
  · rename_i hn
    have absent (g k : String) : (references, [g, k]) ∉ P := by
      intro h
      have hm : references ∈ names := mapped _ h
      simp [hm] at hn
    have hr : ∀ g k, (g, k) ∈ ([] : Edges) ↔ (references, [g, k]) ∈ P ∧ g ∈ guardIds es := by
      simp [absent]
    exact ⟨_, readRole_correct (transition_probes db ts).1 first, by
      simpa only [tagged, List.map_nil, List.append_nil] using covered hea hr⟩
  rename_i hr
  have hr' : references ∈ names := by simpa using hr
  obtain ⟨rs, second, her⟩ := read.guards hr' (guardIds es)
  exact ⟨_, combine first second, covered hea her⟩

/-- The menu reads both declarations and witnesses using the same
database operation. For any supplied event its answer is replay's. -/
theorem lookup_offer (names : List String) (reader : Form) (db : Obj) (P : List Fact) (ts : List String)
    (mapped : ∀ f ∈ P, f.1 ∈ names) (read : ReadsGuards names reader db P)
    (witnesses : ReadsFirst names reader db P) :
    ∃ D, evF (declarationsWith names reader) (.q [db, atoms ts]) = some (popObj D) ∧
      ∀ t ∈ ts, ∀ event : Fact, evF (offerWith names reader) (.q [db, popObj D, .a t, event.obj]) =
        some (tv (permits P t event)) := by
  obtain ⟨D, hD, cover⟩ := declarationsWith_correct names reader db P ts mapped read
  exact ⟨D, hD, fun t ht event => offerWith_correct names reader db P D t event mapped (cover t ht) witnesses⟩

structure LookupCorrect : Prop where
  emitted : ∀ names, declarationsF names = declarationsWith names (.prim "app:roles")
  transitions : ∀ db ts, evF (atRole attaches 2 (.sel 2)) (.q [db, atoms ts]) =
    some (.q (roleProbes attaches 2 ts)) ∧ (roleProbes attaches 2 ts).length = ts.length
  guards : ∀ db es, evF (atRole references 1 guardIdsF) (.q [db, popObj (tagged attaches es)]) =
    some (.q (roleProbes references 1 (guardIds es))) ∧
    (roleProbes references 1 (guardIds es)).length ≤ es.length
  declared : ∀ (names : List String) reader db (P : List Fact) ts,
    (∀ f ∈ P, f.1 ∈ names) → ReadsGuards names reader db P →
    ∃ D, evF (declarationsWith names reader) (.q [db, atoms ts]) = some (popObj D) ∧
      ∀ t ∈ ts, DeclaredAt P D t
  offer : ∀ (names : List String) reader db (P : List Fact) ts,
    (∀ f ∈ P, f.1 ∈ names) → ReadsGuards names reader db P → ReadsFirst names reader db P →
    ∃ D, evF (declarationsWith names reader) (.q [db, atoms ts]) = some (popObj D) ∧
      ∀ t ∈ ts, ∀ event : Fact, evF (offerWith names reader) (.q [db, popObj D, .a t, event.obj]) =
        some (tv (permits P t event))

theorem lookupCorrect : LookupCorrect where
  emitted := fun _ => rfl
  transitions := transition_probes
  guards := reference_probes
  declared := declarationsWith_correct
  offer := lookup_offer

end Core.Serve.Guard
