import LambdaHost.Core.Participation

/-!
A SUBTYPE THAT A RULE DEFINES. `* Each Professor is an Academic that has Rank 'P'` says who is a Professor, and nobody
is entered as one (Halpin and Morgan, 6.5: the definition of a subtype is said, and its population follows). So a fact
that a Professor plays a role in is of an Academic who meets the definition, and what each Professor must have is asked
of every Academic who does.

Both are one test: the objects that play a role and none of some others. Who is a Professor is a fact type of its own,
`Academic is Professor`, whose fact of a member names it twice (InFull.memberObjs).
-/
namespace Core

/-- A role of a fact type, given with the arity and counted from 0, as a leg whose subject is variable 0 and whose other
variables are numbered from k. -/
def playsLeg (k : Nat) (c : String × Nat × Nat) : Join.Leg :=
  { ft := c.1, args := (List.range c.2.1).map fun m => if m = c.2.2 then .var 0 else .var (m + k) }

/-- The first variable that the denied legs of these roles leave free (roleDenied). -/
def freeFrom (cs : List (String × Nat × Nat)) : Nat := (cs.map (·.2.1)).sum + 2

/-- The objects that play the role c and none of the roles cs. -/
def playerTest (head : String) (c : String × Nat × Nat) (cs : List (String × Nat × Nat)) : Join.JRule :=
  { head, out := [.var 0], legs := playsLeg (freeFrom cs) c :: cs.map roleDenied }

theorem playerTest_saidFirst (head : String) (c : String × Nat × Nat) (cs : List (String × Nat × Nat))
    (hc : c.2.2 < c.2.1) : SaidFirst (playerTest head c cs) [playsLeg (freeFrom cs) c] (cs.map roleDenied) := by
  refine ⟨rfl, by simp [playsLeg], fun l hl => ?_, ?_⟩
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl
    rfl
  · constructor
    · intro i hi
      simp only [playerTest, Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hi
      subst hi
      refine ⟨playsLeg (freeFrom cs) c, List.mem_cons_self, ?_⟩
      simp only [playsLeg, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range]
      exact ⟨.var 0, ⟨c.2.2, hc, by simp⟩, rfl⟩
    · intro d hd
      cases hd

theorem playerTest_testWF (head : String) (c : String × Nat × Nat) (cs : List (String × Nat × Nat))
    (hc : c.2.2 < c.2.1) :
    let q := playerTest head c cs
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } :=
  saidFirst_testWF (playerTest_saidFirst head c cs hc)

/-- The variables of a said leg are its subject and those from k on. -/
theorem playsLeg_vars {k i : Nat} {c : String × Nat × Nat} (h : i ∈ Join.vars (playsLeg k c).args) : i = 0 ∨ k ≤ i := by
  simp only [playsLeg, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range] at h
  obtain ⟨a, ⟨m, _, rfl⟩, ha⟩ := h
  by_cases e : m = c.2.2
  · rw [ite_eq_left e] at ha; exact .inl (Option.some.inj ha).symm
  · rw [ite_eq_right e] at ha; have := Option.some.inj ha; omega

/-- The variables of a denied leg are its subject and those between 2 and what the denied legs leave free. -/
theorem roleDenied_vars {i : Nat} {cs : List (String × Nat × Nat)} {d : String × Nat × Nat} (hd : d ∈ cs)
    (h : i ∈ Join.vars (roleDenied d).args) : i = 0 ∨ i < freeFrom cs := by
  simp only [roleDenied, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range] at h
  obtain ⟨a, ⟨m, hm, rfl⟩, ha⟩ := h
  have le : ∀ l : List Nat, ∀ n ∈ l, n ≤ l.sum := by
    intro l
    induction l with
    | nil => intro n hn; cases hn
    | cons a l ih =>
      intro n hn
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := ih n hn; omega
  have := le _ _ (List.mem_map_of_mem (f := (·.2.1)) hd)
  unfold freeFrom
  by_cases e : m = d.2.2
  · rw [ite_eq_left e] at ha; exact .inl (Option.some.inj ha).symm
  · rw [ite_eq_right e] at ha; have := Option.some.inj ha; omega

/-- Exactly the objects that play the role and none of the others are reported. -/
theorem mem_playerTest {P : List Fact} (head : String) (c : String × Nat × Nat) (cs : List (String × Nat × Nat))
    (hc : c.2.2 < c.2.1) (hcs : ∀ d ∈ cs, d.2.2 < d.2.1) (f : Fact) :
    f ∈ Join.derive P (playerTest head c cs) ↔ ∃ x, (∃ v, (c.1, v) ∈ P ∧ v.length = c.2.1 ∧ v[c.2.2]? = some x) ∧
      (∀ d ∈ cs, ∀ v, (d.1, v) ∈ P → v.length = d.2.1 → v[d.2.2]? ≠ some x) ∧ f = (head, [x]) := by
  rw [mem_derive_saidFirst (playerTest_saidFirst head c cs hc)]
  have k2 : 2 ≤ freeFrom cs := by unfold freeFrom; omega
  constructor
  · rintro ⟨σ, h1, h2, -, rfl⟩
    refine ⟨σ 0, ⟨_, h1 _ List.mem_cons_self, by simp [playsLeg], by simp [playsLeg, hc, Join.ev]⟩, ?_, rfl⟩
    intro d hd
    refine (roleDenied_none d (hcs d hd) (σ 0) "").mp ?_
    intro τ h0 _
    let ρ : Nat → String := fun i => if i = 0 then σ 0 else if i < freeFrom cs then τ i else σ i
    have hρ : (roleDenied d).args.map (Join.ev τ) = (roleDenied d).args.map (Join.ev ρ) := by
      refine List.map_congr_left fun a ha => ?_
      cases a with
      | val c => rfl
      | var i =>
        have hi : i ∈ Join.vars (roleDenied d).args := List.mem_filterMap.mpr ⟨.var i, ha, rfl⟩
        show τ i = ρ i
        rcases roleDenied_vars hd hi with rfl | hi
        · simp [ρ, h0]
        · by_cases i0 : i = 0
          · subst i0; simp [ρ, h0]
          · simp [ρ, i0, hi]
    rw [hρ]
    refine h2 _ (List.mem_map_of_mem hd) ρ ?_
    intro l hl i hi
    obtain rfl := List.mem_singleton.mp hl
    rcases playsLeg_vars hi with rfl | hi
    · simp [ρ]
    · simp [ρ, show i ≠ 0 by omega, show ¬ i < freeFrom cs by omega]
  · rintro ⟨x, ⟨v, hv, hl, hx⟩, hn, rfl⟩
    refine ⟨fun i => if i = 0 then x else v.getD (i - freeFrom cs) "", ?_, ?_, by simp [playerTest], ?_⟩
    · intro l hl'
      obtain rfl := List.mem_singleton.mp hl'
      have e : (playsLeg (freeFrom cs) c).args.map
          (Join.ev fun i => if i = 0 then x else v.getD (i - freeFrom cs) "") = v := by
        apply List.ext_getElem (by simp [playsLeg, hl])
        intro m h1 h2
        simp only [playsLeg, List.getElem_map, List.getElem_range]
        split
        · rename_i hm
          subst hm
          rw [List.getElem?_eq_getElem h2] at hx
          simpa [Join.ev] using (Option.some.inj hx).symm
        · have h0 : ¬ m + freeFrom cs = 0 := by omega
          simp only [Join.ev, ite_eq_right h0]
          simp [List.getD_eq_getElem?_getD, h2]
      show (c.1, _) ∈ P
      rw [e]; exact hv
    · intro l hl' τ hag
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl'
      have h0 : τ 0 = x := hag _ List.mem_cons_self 0 (by
        simp only [playsLeg, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range]
        exact ⟨.var 0, ⟨c.2.2, hc, by simp⟩, rfl⟩)
      exact (roleDenied_none d (hcs d hd) x (τ 1)).mpr (hn d hd) τ h0 rfl
    · simp [playerTest, Join.ev]

/-- What the test asks: whatever plays the role plays one of the others. -/
theorem playerTest_holds {P : List Fact} (head : String) (c : String × Nat × Nat) (cs : List (String × Nat × Nat))
    (hc : c.2.2 < c.2.1) (hcs : ∀ d ∈ cs, d.2.2 < d.2.1) :
    (∀ f, f ∉ Join.derive P (playerTest head c cs)) ↔
      ∀ v x, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? = some x →
        ∃ d ∈ cs, ∃ w, (d.1, w) ∈ P ∧ w.length = d.2.1 ∧ w[d.2.2]? = some x := by
  constructor
  · intro h v x hv hl hx
    refine Classical.byContradiction fun hno => h (head, [x]) ((mem_playerTest head c cs hc hcs _).mpr
      ⟨x, ⟨v, hv, hl, hx⟩, fun d hd w hw hwl hwx => hno ⟨d, hd, w, hw, hwl, hwx⟩, rfl⟩)
  · intro h f hf
    obtain ⟨x, ⟨v, hv, hl, hx⟩, hn, -⟩ := (mem_playerTest head c cs hc hcs _).mp hf
    obtain ⟨d, hd, w, hw, hwl, hwx⟩ := h v x hv hl hx
    exact hn d hd w hw hwl hwx

end Core
