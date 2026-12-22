import LambdaHost.Core.Bootstrap

namespace Core.KernelSeed
open Bootstrap (vocabulary)

theorem exported (p : List Fact) : slice (Bootstrap.declarations p) = slice p := by
  apply retained
  intro f h
  apply List.contains_iff_mem.mpr
  simp only [Bootstrap.exported, Bootstrap.relations, List.mem_append, h, true_or]

/-- Extract and validate before consulting the reference witness. -/
def extract (p : List Fact) : Option Schema := bootstrap (slice p)

def agrees (p : List Fact) : Bool := extract p == some metaSchema

theorem extract_perm {p q : List Fact} (h : p.Perm q) : extract p = extract q :=
  bootstrap_perm (slice_perm h)

/-- Consequences for any accepted self-description. These conditions
are independent of the comparison with the particular AREST seed. -/
structure Fixed (p : List Fact) (s : Schema) : Prop where
  original : (slice p).Perm (describe s)
  canonical : reflect (describe s) = s
  stable : extract (describe s) = some s
  complete : completeSeed s = true
  valid : validate s (describe s) = s.ucs.map (fun _ => some (.q []))

theorem fixed {p : List Fact} {s : Schema} (success : extract p = some s) : Fixed p s := by
  have h := success
  unfold extract bootstrap at h
  simp only at h
  split at h
  · rename_i test
    simp only [Bool.and_eq_true, List.isPerm_iff, List.all_eq_true] at test
    have hs := Option.some.inj h
    rw [hs] at test
    obtain ⟨⟨rows,ok⟩,valid⟩ := test
    refine ⟨rows, (reflect_perm rows.symm).trans hs, ?_, ok, ?_⟩
    · rw [← extract_perm rows, extract, slice_closed]
      exact success
    · have eq : ∀ x ∈ validate s (describe s), x = some (.q []) := by
        intro x hx
        specialize valid x hx
        split at valid <;> first | rfl | contradiction
      rw [validate, List.map_inj_left]
      exact fun _ hu => eq _ (List.mem_map_of_mem hu)
  · contradiction

/-- Comparing the result is necessary and sufficient for exact recovery
of the independent witness, with no missing or extra seed rows. -/
theorem agrees_iff (p : List Fact) : agrees p = true ↔ (slice p).Perm seed := by
  rw [agrees, beq_iff_eq]
  exact ⟨fun h => (fixed h).original, seed_boot⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
/-- The standalone seed is already its own projection. -/
theorem original : slice seed = seed := by decide +kernel

theorem boots : extract seed = some metaSchema := by
  rw [extract, original]
  exact seed_boot (.refl _)

/-- Admission by the actual reader entails the reference fixed point.
No additional hypothesis about the seed rows is required. -/
theorem replay_seed {p : List Fact} {m : Bootstrap.Model} {s : CSchema}
    (h : Bootstrap.replay p = .ok (m, s)) :
    KernelCompiler.boot givenFuel (slice p) = some metaSchema := by
  unfold Bootstrap.replay at h
  split at h
  · cases h
  · rename_i model ok
    exact Bootstrap.rebuild_seed ok

/-- One raw population supplies the kernel and the entire executable
schema. Both results survive every enumeration of the declaration cells. -/
theorem published {objs : List Verbalization.Obj} {stored : List Verbalization.BReading}
    {b : Bootstrap.Result} {p : List Fact}
    (h : Bootstrap.fromReadings objs (compileFast objs) stored = .ok (some b))
    (hp : p.Perm (Bootstrap.declarations b.facts)) :
    extract p = some metaSchema ∧ (slice p).Perm seed ∧
    Bootstrap.replay p = .ok (b.model, Bootstrap.withParticipation objs (schemaOf objs, shortHeads objs)) := by
  have opened := (Bootstrap.fromReadings_replay h hp).1
  have good : extract p = some metaSchema := KernelCompiler.sound (replay_seed opened)
  exact ⟨good, (fixed good).original, opened⟩

structure Correct : Prop where
  initial : extract seed = some metaSchema
  permutation : ∀ {p q : List Fact}, p.Perm q → extract p = extract q
  closed : ∀ p, slice (slice p) = slice p
  locality : ∀ p keep, (∀ f : Fact, f.1 ∈ vocabulary → keep f = true) →
    slice (p.filter keep) = slice p
  declarations : ∀ p, slice (Bootstrap.declarations p) = slice p
  fixedPoint : ∀ {p s}, extract p = some s → Fixed p s
  exactRows : ∀ p, agrees p = true ↔ (slice p).Perm seed
  publication : ∀ {objs stored b p},
    Bootstrap.fromReadings objs (compileFast objs) stored = .ok (some b) →
    List.Perm p (Bootstrap.declarations b.facts) →
    extract p = some metaSchema ∧ (slice p).Perm seed ∧
    Bootstrap.replay p = .ok (b.model, Bootstrap.withParticipation objs (schemaOf objs, shortHeads objs))

theorem correct : Correct :=
  ⟨boots, extract_perm, slice_closed, retained, exported, fixed, agrees_iff, published⟩

section
-- Neither unrelated rows nor a separate mandatory on an occupied role
-- alter the extracted UC. A conflicting owner, a cross-relation span
-- or a duplicate occurrence of one of the seed rows must be detected.
private def extended : List Fact :=
  [(hasRole,["Other","r"]), (playedBy,["Role","r"]),
    (classified,["M","MC"]), (modality,["M","Alethic"]), (spans,["M",hasRole ++ ".2"])] ++ seed

#guard agrees extended.reverse
#guard !agrees ((hasRole,["Other",hasRole ++ ".2"]) :: extended)
#guard !agrees ((spans,[hasRole ++ ".uc.1","r"]) :: extended)
#guard !agrees ((atPos,[hasRole ++ ".1","1",hasRole ++ ".primary"]) :: seed)
#guard !agrees (seed.erase (atPos,[hasRole ++ ".1","1",hasRole ++ ".primary"]))
end

end Core.KernelSeed
