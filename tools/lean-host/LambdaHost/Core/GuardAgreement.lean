import LambdaHost.Core.WalkImpact
import LambdaHost.Core.Bootstrap
import LambdaHost.Core.GuardEvents
import LambdaHost.Core.GuardLookup
import LambdaHost.Core.GuardImpact

namespace Core.Serve.Guard

/-- Exporting the structural relations retains every attachment and
reference. Witnesses are still facts of the application population. -/
theorem exported_groups (P : List Fact) (tr : String) :
    groups (Bootstrap.declarations P) tr = groups P tr := by
  apply groups_filter
  intro f _ h
  rcases h with h | h <;> rw [h] <;> decide

/-- A menu can only supply the subject in the trigger role. Completing
the other roles preserves the guard test for a fixed population. -/
theorem fill {P : List Fact} {tr k x : String} {xs : List String}
    (h : permits P tr (k, [x]) = true) (hx : x ∈ xs) : permits P tr (k, xs) = true := by
  rw [permits_iff] at h ⊢
  intro g hg
  refine ⟨(h g hg).1, fun r hr => ?_⟩
  rcases (h g hg).2 r hr with he | ⟨a, ha, hw⟩
  · exact .inl he
  · have eq : a = x := List.mem_singleton.mp ha
    exact .inr ⟨a, eq.symm ▸ hx, hw⟩

/-- On the same population and event, a true guard response at the
navigation boundary is equivalent to passing the emitted event filter.
The filter sees the event in its input, the offer can consider it earlier. -/
theorem agrees {P D : List Fact} {names : List String} {reader : Form} {db : Obj} {tr : String}
    {e : Fact} (mapped : ∀ f ∈ P, f.1 ∈ names) (decl : DeclaredAt P D tr)
    (reads : ReadsFirst names reader db P) (present : e ∈ P) :
    evF (offerWith names reader) (.q [db, popObj D, .a tr, e.obj]) = some T ↔
      e ∈ (sliceOf P e.1).filter (permits P tr) := by
  rw [offerWith_correct _ _ _ _ _ _ _ mapped decl reads]
  cases h : permits P tr e <;> simp [tv, T, F, sliceOf, present, h]

/-- Fixing the machine definition, reorder facts, including the guard
declarations, their witnesses and competing events, in any way. -/
theorem replay_perm {ik cur passed x : String} {ms : List Machine} {P Q : List Fact}
    (h : P.Perm Q) (f : Fact) (hx : f.2.head? = some x) :
    f ∈ walk ik cur ms P passed ↔ f ∈ walk ik cur ms Q passed :=
  walk_subject_perm h f hx

/-- Reverse discovery on unchanged declarations. The first reply binds
the affected heads at role two of references. The second binds those
guards at role one of attachments. This slice finds relevant pairs,
but does not contain every reference of an attached guard. -/
def DiscoveryCorrect : Prop :=
  ∀ (P : List Fact) (heads : List String) (rs es : Edges),
    (∀ g k, (g,k) ∈ rs ↔ (references, [g,k]) ∈ P ∧ k ∈ heads) →
    (∀ g t, (g,t) ∈ es ↔ (attaches, [g,t]) ∈ P ∧ g ∈ guardIds rs) →
    ∀ g t k, ((g,k) ∈ rs ∧ (g,t) ∈ es) ↔
      (references, [g,k]) ∈ P ∧ k ∈ heads ∧ (attaches, [g,t]) ∈ P

theorem discoveryCorrect : DiscoveryCorrect := by
  intro P heads rs es refs links g t k
  constructor
  · rintro ⟨r, e⟩
    exact ⟨((refs g k).mp r).1, ((refs g k).mp r).2, ((links g t).mp e).1⟩
  · rintro ⟨r, h, e⟩
    have row := (refs g k).mpr ⟨r, h⟩
    exact ⟨row, (links g t).mpr ⟨e, mem_ddS.mpr (List.mem_map.mpr ⟨(g,k), row, rfl⟩)⟩⟩

/-- Include every machine of every selected subject in the revised
population. Subjects reached through a reverse event participate too. -/
def selectedSteps (ik : String) (ms : List Machine) (Q : List Fact) (xs : List String) :=
  ddS (ms.flatMap fun m =>
    if xs.any (fun x => Q.contains (ik,[x,m.ty])) then m.steps.map (·.tr) else [])

/-- The forward read uses the full declarations P, independently of
the discovery slice. A guard with no references must still block the
transition. Membership comes from the revised population Q. -/
def LiveCorrect : Prop :=
  ∀ names reader db P ik ms Q xs, (∀ f ∈ P, f.1 ∈ names) → ReadsGuards names reader db P →
    ∃ D, evF (declarationsWith names reader) (.q [db, atoms (selectedSteps ik ms Q xs)]) =
      some (popObj D) ∧
      ∀ m ∈ ms, ∀ x ∈ xs, (ik,[x,m.ty]) ∈ Q → ∀ st ∈ m.steps,
        DeclaredAt P D st.tr ∧ ∀ event,
          holds (groups D st.tr) event P = permits P st.tr event ∧
          ∀ g, (attaches, [g,st.tr]) ∈ P → (∀ k, (references, [g,k]) ∉ P) →
            holds (groups D st.tr) event P = false

theorem liveCorrect : LiveCorrect := by
  intro names reader db P ik ms Q xs mapped read
  obtain ⟨D, result, covered⟩ := declarationsWith_correct names reader db P (selectedSteps ik ms Q xs) mapped read
  refine ⟨D, result, ?_⟩
  intro m hm x hx typed st hs
  have selected : xs.any (fun y => Q.contains (ik,[y,m.ty])) = true :=
    List.any_eq_true.mpr ⟨x, hx, by simpa using typed⟩
  have member : st.tr ∈ selectedSteps ik ms Q xs := by
    refine mem_ddS.mpr (List.mem_flatMap.mpr ⟨m, hm, ?_⟩)
    rw [ite_eq_left selected]
    exact List.mem_map_of_mem hs
  have decl := covered st.tr member
  refine ⟨decl, fun event => ⟨permits_of_declarations event decl, ?_⟩⟩
  intro g attached absent
  rw [permits_of_declarations event decl]
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨k, hk⟩ := ((permits_iff P st.tr event).mp allowed g attached).1
  exact absent k hk

structure Agreement : Prop where
  discovery : DiscoveryCorrect
  live : LiveCorrect
  declaration : GroupsCorrect
  condition : Correct
  event : EventsCorrect
  offer : OfferCorrect
  lookup : LookupCorrect
  impact : ImpactCorrect
  passage : GuardedWalk
  retained : ∀ P tr, groups (Bootstrap.declarations P) tr = groups P tr
  completion : ∀ {P tr k x xs}, permits P tr (k, [x]) = true → x ∈ xs → permits P tr (k, xs) = true
  same : ∀ {P D : List Fact} {names reader db tr} {e : Fact}, (∀ f ∈ P, f.1 ∈ names) →
    DeclaredAt P D tr → ReadsFirst names reader db P → e ∈ P →
    (evF (offerWith names reader) (.q [db, popObj D, .a tr, e.obj]) = some T ↔
      e ∈ (sliceOf P e.1).filter (permits P tr))
  replay : ∀ {ik cur passed x ms} {P Q : List Fact}, P.Perm Q → ∀ f : Fact, f.2.head? = some x →
    (f ∈ walk ik cur ms P passed ↔ f ∈ walk ik cur ms Q passed)

theorem agreement : Agreement where
  discovery := discoveryCorrect
  live := liveCorrect
  declaration := groupsCorrect
  condition := correct
  event := eventsCorrect
  offer := offerCorrect
  lookup := lookupCorrect
  impact := impactCorrect
  passage := guardedWalk
  retained := exported_groups
  completion := fill
  same := agrees
  replay := replay_perm

end Core.Serve.Guard
