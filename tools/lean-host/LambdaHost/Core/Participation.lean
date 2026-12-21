import LambdaHost.Core.Readings

namespace Core

/-- A typed filing supplies the population even when an instance has only
its identifier. The same identifier can be filed under several types. -/
def participationLeg (ik noun : String) : Join.Leg :=
  { ft := ik, args := [.var 0, .val noun] }

/-- A direct subtype link is witnessed by filing the same identifier under the subtype. -/
def subtypeDenied (ik sub : String) : Join.Leg :=
  { participationLeg ik sub with neg := true }

/-- A mandatory disjunction over a type's fact roles. Each triple names a
fact type, its arity and the zero-based position of one role. Direct
subtype links use the filings of their subtypes. -/
def participationTest (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String := []) : Join.JRule :=
  { head := noun ++ " participates", out := [.var 0],
    legs := participationLeg ik noun :: (cs.map roleDenied ++ subs.map (subtypeDenied ik)) }

theorem participationTest_saidFirst (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String) :
    SaidFirst (participationTest ik noun cs subs) [participationLeg ik noun]
      (cs.map roleDenied ++ subs.map (subtypeDenied ik)) := by
  refine ⟨rfl, by simp [participationLeg], fun l hl => ?_, (Join.safeB_iff _).mp rfl⟩
  rcases List.mem_append.mp hl with hr | hs
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
    rfl
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    rfl

theorem participationTest_testWF (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String) :
    let q := participationTest ik noun cs subs
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } :=
  saidFirst_testWF (participationTest_saidFirst ik noun cs subs)

/-- Exactly the instances filed under this type that play none of the
selected roles are reported. Each denied leg binds its other roles locally. -/
theorem mem_participationTest {P : List Fact} (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) (f : Fact) :
    f ∈ Join.derive P (participationTest ik noun cs subs) ↔ ∃ x, (ik, [x, noun]) ∈ P ∧
      (∀ s ∈ subs, (ik, [x, s]) ∉ P) ∧
      (∀ c ∈ cs, ∀ v, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? ≠ some x) ∧
      f = (noun ++ " participates", [x]) := by
  rw [mem_derive_saidFirst (participationTest_saidFirst ik noun cs subs)]
  constructor
  · rintro ⟨σ, h1, h2, -, rfl⟩
    refine ⟨σ 0, ?_, ?_, fun c hc => (roleDenied_none c (hcs c hc) (σ 0) "").mp ?_, rfl⟩
    · exact h1 _ List.mem_cons_self
    · intro s hs
      exact h2 _ (List.mem_append.mpr (.inr (List.mem_map_of_mem hs))) σ (fun _ _ _ _ => rfl)
    · intro τ h0 _
      exact h2 _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hc))) τ (by simp [participationLeg, Join.vars, h0])
  · rintro ⟨x, hx, hs, hn, rfl⟩
    refine ⟨fun _ => x, ?_, ?_, by simp [participationTest], rfl⟩
    · rintro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact hx
    · intro l hl τ hag
      have h0 : τ 0 = x := hag _ List.mem_cons_self 0 (by simp [participationLeg, Join.vars])
      rcases List.mem_append.mp hl with hr | ht
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        exact (roleDenied_none c (hcs c hc) x (τ 1)).mpr (hn c hc) τ h0 rfl
      · obtain ⟨s, hsub, rfl⟩ := List.mem_map.mp ht
        simpa [subtypeDenied, participationLeg, Join.ev, h0] using hs s hsub

/-- Each instance is filed under a selected subtype or plays a selected role. -/
def participationHolds (P : List Fact) (ik noun : String) (cs : List (String × Nat × Nat))
    (subs : List String := []) : Prop :=
  ∀ x, (ik, [x, noun]) ∈ P → (∃ s ∈ subs, (ik, [x, s]) ∈ P) ∨
    ∃ c ∈ cs, ∃ v, (c.1, v) ∈ P ∧ v.length = c.2.1 ∧ v[c.2.2]? = some x

theorem participationHolds_iff {P : List Fact} (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) :
    (∀ f, f ∉ Join.derive P (participationTest ik noun cs subs)) ↔ participationHolds P ik noun cs subs := by
  constructor
  · intro hv x hx
    exact Classical.byContradiction fun hn => hv _ ((mem_participationTest ik noun cs subs hcs _).mpr
      ⟨x, hx, fun s hs he => hn (.inl ⟨s, hs, he⟩), fun c hc v hcv hl he => hn (.inr ⟨c, hc, v, hcv, hl, he⟩), rfl⟩)
  · intro h f hf
    obtain ⟨x, hx, hs, hn, -⟩ := (mem_participationTest ik noun cs subs hcs f).mp hf
    rcases h x hx with ⟨s, hsub, he⟩ | ⟨c, hc, v, hcv, hl, he⟩
    · exact hs s hsub he
    · exact hn c hc v hcv hl he

/-- An instance of the type, filed under none of the subtypes and playing none of the roles. -/
def Unparticipating (P : List Fact) (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (x : String) : Prop :=
  (ik, [x, noun]) ∈ P ∧ (∀ s ∈ subs, (ik, [x, s]) ∉ P) ∧
    ∀ c ∈ cs, ∀ v, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? ≠ some x

/-- The test reports exactly the instances that do not participate. -/
theorem participationTest_reports {P : List Fact} (ik noun : String) (cs : List (String × Nat × Nat))
    (subs : List String) (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) (x : String) :
    (noun ++ " participates", [x]) ∈ Join.derive P (participationTest ik noun cs subs) ↔
      Unparticipating P ik noun cs subs x := by
  rw [mem_participationTest ik noun cs subs hcs]
  constructor
  · rintro ⟨y, hy, hs, hn, he⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj he
    have hxy : x = y := by simpa using h2
    subst hxy
    exact ⟨hy, hs, hn⟩
  · rintro ⟨hy, hs, hn⟩
    exact ⟨x, hy, hs, hn, rfl⟩

/-- Read a test's type, roles and subtypes back from its legs: the filing
leg first, then the role legs, whose arguments are all variables, then the
subtype legs. -/
def participationGuess (q : Join.JRule) : Option (String × List (String × Nat × Nat) × List String) :=
  match q.legs with
  | l :: ls =>
    match l.args with
    | [.var 0, .val noun] =>
      let isVar : Join.Arg → Bool := fun
        | .var _ => true
        | .val _ => false
      let (rs, ss) := ls.span fun (l : Join.Leg) => l.args.all isVar
      let cs := rs.map fun (l : Join.Leg) => (l.ft, l.args.length, l.args.idxOf (Join.Arg.var 0))
      let subOf : Join.Leg → Option String := fun l => match l.args with
        | [.var 0, .val s] => some s
        | _ => none
      (ss.mapM subOf).map fun subs => (noun, cs, subs)
    | _ => none
  | [] => none

/-- A test is a participation test exactly where rebuilding it from what
was read back gives the same test. -/
def participationOf? (ik : String) (q : Join.JRule) : Option (String × List (String × Nat × Nat) × List String) :=
  match participationGuess q with
  | some (noun, cs, subs) =>
    if cs.all (fun c => decide (c.2.2 < c.2.1)) && q == participationTest ik noun cs subs then
      some (noun, cs, subs)
    else none
  | none => none

theorem participationOf?_sound {ik : String} {q : Join.JRule} {noun : String} {cs : List (String × Nat × Nat)}
    {subs : List String} (h : participationOf? ik q = some (noun, cs, subs)) :
    q = participationTest ik noun cs subs ∧ ∀ c ∈ cs, c.2.2 < c.2.1 := by
  unfold participationOf? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨hc.2, hc.1⟩
    · simp at h
  · simp at h

end Core
