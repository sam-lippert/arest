import LambdaHost.Core.Fixpoint
import LambdaHost.Core.Bridge
import LambdaHost.Core.DedupSort
import LambdaHost.Core.Emit
/-
CLOSING: ROUNDS WHILE A ROUND ADDS A FACT. A closing round (growSpec) adds to the population only the facts the rules
derive over it that it does not hold, and closing (closeN) runs such rounds until one adds nothing. As forms: the
derived facts (derivedF, every rule's join), each paired with the population and kept where it is no member of it
(newF), appended to the population (growF); whether a round adds a fact is whether that is not null (growsF). Closing
is lambda's own WHILE over those two forms (closeV), a form the mu already has: no new primitive, and no dedup, so the
bridge needs no bound on what it is applied to.

Each round that adds a fact adds a candidate the population lacked (derived_bounded: a derived fact is a candidate of
Core.Fixpoint), so as many rounds as there are candidates close the population (close_fuel); the mu's WHILE answers
closing wherever closing closes (closeV_den), so with close_fuel it answers on every population, and a host stops at
the first round that adds nothing. What closing holds is the population and is left as it is by a round, and it is below every set
above the population that a round leaves as it is and that holds, of each fact type a rule denies, only the
population's facts (close_least), as Lemma 1's iterate is (Core.Fixpoint.iterSpec_least); where no rule derives a fact
type a rule denies (Join.DeniedFixed) it is such a set itself, so the least one. A closing round holds the facts a
round does (grow_step), and a rule derives only by which facts a population holds (derive_same), so closing holds
exactly the facts the iterate holds from Lemma 1's bound on, whatever the rules deny (close_iter); and whether a
population validates depends only on which facts it holds (validSpec_same), so closing commits exactly where the
iterate does. Closing may hold a fact more than once, as the iterate does.

createWV is create with closing in place of a number of rounds: the population and the input joined, closed by WHILE,
and the commit (commitF) over what that gives and the population as it was; under the mu it answers createWSpec
(createW_mu). A host runs it with no round count to choose.
-/
namespace Core
open Finiteness Mu Algebra

/-! ### The closing round, as specified -/

/-- What the rules derive over s. -/
def derivedSpec (R : List Join.JRule) (s : List Fact) : List Fact := R.flatMap (Join.derive s)

/-- The derived facts s lacks. -/
def newSpec (R : List Join.JRule) (s : List Fact) : List Fact := (derivedSpec R s).filter fun f => !decide (f ∈ s)

/-- A closing round: s, then the derived facts it lacks. -/
def growSpec (R : List Join.JRule) (s : List Fact) : List Fact := s ++ newSpec R s

/-- Closing rounds while one adds a fact, at most k of them. -/
def closeN (R : List Join.JRule) : Nat → List Fact → List Fact
  | 0, s => s
  | k + 1, s => if (newSpec R s).isEmpty then s else closeN R k (growSpec R s)

/-! ### The closing round, as forms -/

/-- What the rules derive over a population. -/
def derivedF (R : List Join.JRule) : Form := catF (R.map JoinForm.compileJR)

/-- The derived facts the population lacks: each derived fact paired with the population, kept where it is no member
of it, and taken back out of the pair. -/
def newF (R : List Join.JRule) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "member")))
    (.comp (.prim "distr") (.pair (derivedF R) (.prim "id"))))

/-- A closing round: the population, then the derived facts it lacks. -/
def growF (R : List Join.JRule) : Form := .comp (.prim "concat") (.pair (.prim "id") (newF R))

/-- Whether a closing round adds a fact. -/
def growsF (R : List Join.JRule) : Form := .comp (.prim "not") (.comp (.prim "null") (newF R))

theorem obj_beq_eq (a b : Fact) : Obj.beq a.obj b.obj = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [(DS.beq_iff _ _).mpr rfl]
  · have : Obj.beq a.obj b.obj ≠ true := by
      intro hb
      apply h
      have := (DS.beq_iff _ _).mp hb
      simp only [Fact.obj, Obj.q.injEq, List.cons.injEq, Obj.a.injEq] at this
      obtain ⟨h1, h2⟩ := this
      exact Prod.ext h1 ((List.map_inj_right (fun x y hxy => by injection hxy)).mp h2)
    simp [h, this]

theorem derivedF_correct (R : List Join.JRule) (hR : RulesWF R) (s : List Fact) :
    evF (derivedF R) (popObj s) = some (popObj (derivedSpec R s)) := by
  have hc := cat_obj (popObj s) (R.map fun r => (JoinForm.compileJR r, (Join.derive s r).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      exact JoinForm.compileJR_correct s r (hR r hr).1)
  rw [List.map_map] at hc
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (JoinForm.compileJR r, (Join.derive s r).map Fact.obj)) =
      JoinForm.compileJR := rfl
  rw [hfst] at hc
  rw [derivedF, hc]
  simp [popObj, derivedSpec, List.flatMap_map, List.map_flatMap]

theorem notMember_fact (s : List Fact) (f : Fact) :
    evF (.comp (.prim "not") (.prim "member")) (.q [f.obj, popObj s]) = some (tv !(decide (f ∈ s))) := by
  rw [evF_comp, evF_prim, show popObj s = Obj.q (s.map Fact.obj) from rfl, prim_member,
    any_beq_emb Fact.obj obj_beq_eq f s, Option.bind_some, evF_prim, prim_not]
  congr

theorem newF_correct (R : List Join.JRule) (hR : RulesWF R) (s : List Fact) :
    evF (newF R) (popObj s) = some (popObj (newSpec R s)) := by
  rw [newF, evF_comp, evF_comp, evF_comp, evF_pair, derivedF_correct R hR s, evF_prim, prim_id]
  simp only [Option.bind_some]
  rw [show popObj (derivedSpec R s) = Obj.q ((derivedSpec R s).map Fact.obj) from rfl, evF_prim, prim_distr,
    Option.bind_some, List.map_map, evF_filter _ _ (by
      intro y hy
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
      simp [notMember_fact])]
  simp only [Option.bind_some]
  rw [List.filter_map, evF_alpha, List.mapM_map]
  have : ∀ f ∈ (derivedSpec R s).filter ((fun y => holds (evF (.comp (.prim "not") (.prim "member")) y)) ∘
      (fun y => Obj.q [y, popObj s]) ∘ Fact.obj), (evF (.sel 1) ∘ ((fun y => Obj.q [y, popObj s]) ∘ Fact.obj)) f =
      some f.obj := by
    intro f _; simp [evF_sel]
  rw [mapM_some _ _ _ this]
  have hfl : (derivedSpec R s).filter ((fun y => holds (evF (.comp (.prim "not") (.prim "member")) y)) ∘
      (fun y => Obj.q [y, popObj s]) ∘ Fact.obj) = newSpec R s := by
    rw [newSpec]; congr 1; funext f; simp [Function.comp_def, notMember_fact, holds_tv]
  rw [hfl]; rfl

theorem growF_correct (R : List Join.JRule) (hR : RulesWF R) (s : List Fact) :
    evF (growF R) (popObj s) = some (popObj (growSpec R s)) := by
  rw [growF, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some, newF_correct R hR s, Option.bind_some,
    Option.bind_some, show popObj s = Obj.q (s.map Fact.obj) from rfl,
    show popObj (newSpec R s) = Obj.q ((newSpec R s).map Fact.obj) from rfl, evF_prim, prim_concat2]
  simp [growSpec, popObj]

theorem growsF_correct (R : List Join.JRule) (hR : RulesWF R) (s : List Fact) :
    evF (growsF R) (popObj s) = some (tv !(newSpec R s).isEmpty) := by
  rw [growsF, evF_comp, evF_comp, newF_correct R hR s, Option.bind_some,
    show popObj (newSpec R s) = Obj.q ((newSpec R s).map Fact.obj) from rfl, evF_prim, prim_null, Option.bind_some,
    evF_prim, prim_not, List.isEmpty_map]

theorem derivedF_noDedup (R : List Join.JRule) : (derivedF R).usesDedup = false :=
  catF_noDedup _ (by intro f hf; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact JoinForm.compileJR_noDedup r)

theorem newF_noDedup (R : List Join.JRule) : (newF R).usesDedup = false := by
  simp [newF, Form.usesDedup, derivedF_noDedup]

theorem growF_noDedup (R : List Join.JRule) : (growF R).usesDedup = false := by
  simp [growF, Form.usesDedup, newF_noDedup]

theorem growsF_noDedup (R : List Join.JRule) : (growsF R).usesDedup = false := by
  simp [growsF, Form.usesDedup, newF_noDedup]

/-! ### Closing under the mu -/

/-- Closing rounds while one adds a fact: lambda's WHILE over the round's two forms. -/
def closeV (R : List Join.JRule) : V := form "WHILE" [(growsF R).toV, (growF R).toV]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hw : defs["WHILE"]? = none)
include hd hw

/-- Where k closing rounds close s, the mu's WHILE answers them. -/
theorem closeV_den (R : List Join.JRule) (hR : RulesWF R) :
    ∀ k s, (newSpec R (closeN R k s)).isEmpty = true →
      Den defs reg (closeV R) (popObj s).toV = some (popObj (closeN R k s)).toV
  | 0, s, h => by
    rw [closeV, Den_while defs reg hw, bridge_pure hd _ (growsF_noDedup R) _ _ (growsF_correct R hR s),
      Option.bind_some, isT_toV, holds_tv]
    simp only [closeN] at h ⊢
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | k + 1, s, h => by
    rw [closeV, Den_while defs reg hw, bridge_pure hd _ (growsF_noDedup R) _ _ (growsF_correct R hR s),
      Option.bind_some, isT_toV, holds_tv]
    by_cases he : (newSpec R s).isEmpty = true
    · simp only [closeN, he, ↓reduceIte] at h ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hc : closeN R (k + 1) s = closeN R k (growSpec R s) := by simp [closeN, he]
      rw [hc] at h ⊢
      simp only [Bool.not_eq_true] at he
      simp only [he, Bool.not_false, ↓reduceIte]
      rw [bridge_pure hd _ (growF_noDedup R) _ _ (growF_correct R hR s), Option.bind_some]
      exact closeV_den R hR k (growSpec R s) h

end mu

/-! ### Enough rounds -/

theorem derived_bounded (R : List Join.JRule) (hR : RulesWF R) (P s : List Fact) (h : Sub s (cand R P)) {x : Fact}
    (hx : x ∈ derivedSpec R s) : x ∈ cand R P := by
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hx
  have hv : ∀ y ∈ x.2, y ∈ cvals R P := by
    intro y hy
    rcases Join.derive_vals hd y hy with ⟨g, hg, hyg⟩ | hy
    · exact vals_cand R P (mem_vals.mpr ⟨g, h g hg, hyg⟩)
    · simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨r, hr, by simp only [outVals, List.mem_filterMap]; exact ⟨_, hy, rfl⟩⟩
  obtain ⟨h1, h2⟩ := derive_shape hd
  rw [(hR r hr).2] at h2
  obtain ⟨ft, vs⟩ := x
  simp only at h1 h2 hv
  subst h1
  match vs, h2 with
  | [a, c], _ =>
    simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨r, hr, a, hv a (by simp), c, hv c (by simp), rfl⟩

/-- The candidates s does not hold. -/
def unheld (R : List Join.JRule) (P s : List Fact) : Nat := (cand R P).countP fun f => !decide (f ∈ s)

theorem countP_lt {α : Type} (p q : α → Bool) : ∀ (L : List α), (∀ x ∈ L, p x = true → q x = true) →
    ∀ x ∈ L, q x = true → p x = false → L.countP p < L.countP q
  | [], _, _, hx, _, _ => by cases hx
  | y :: L, hpq, x, hx, hq, hp => by
    rw [List.countP_cons, List.countP_cons]
    have hm := List.countP_mono_left (l := L) (p := p) (q := q) (fun z hz => hpq z (List.mem_cons_of_mem _ hz))
    have hy := hpq y List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hp, hq]; omega
    · have := countP_lt p q L (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) x hx hq hp
      cases hpy : p y <;> cases hqy : q y <;> simp_all <;> omega

theorem sub_growSpec (R : List Join.JRule) (s : List Fact) : Sub s (growSpec R s) := fun _ hx =>
  List.mem_append_left _ hx

theorem mem_newSpec {R : List Join.JRule} {s : List Fact} {x : Fact} :
    x ∈ newSpec R s ↔ x ∈ derivedSpec R s ∧ x ∉ s := by
  simp [newSpec]

/-- As many closing rounds as s leaves candidates unheld close it. -/
theorem close_fuel (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) :
    ∀ k s, Sub s (cand R P) → unheld R P s ≤ k → (newSpec R (closeN R k s)).isEmpty = true
  | k, s, hs, hk => by
    by_cases he : (newSpec R s).isEmpty = true
    · cases k <;> simp [closeN, he]
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using he)
      obtain ⟨hxd, hxs⟩ := mem_newSpec.mp hx
      have hxc := derived_bounded R hR P s hs hxd
      have hg : Sub (growSpec R s) (cand R P) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · exact derived_bounded R hR P s hs (mem_newSpec.mp hy).1
      have hlt : unheld R P (growSpec R s) < unheld R P s :=
        countP_lt _ _ _ (fun z _ hz => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz ⊢
          exact fun h => hz (sub_growSpec R s z h)) x hxc
          (by simpa using hxs) (by simp [growSpec, hx])
      match k with
      | 0 => omega
      | k + 1 =>
        simp only [closeN, he, ↓reduceIte, Bool.false_eq_true]
        exact close_fuel R hR P k (growSpec R s) hg (by omega)

/-- Closing the population: as many rounds as it has candidates, which close it (close_closed). -/
def closeSpec (R : List Join.JRule) (P : List Fact) : List Fact := closeN R (rounds R P) P

theorem close_closed (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) :
    (newSpec R (closeSpec R P)).isEmpty = true :=
  close_fuel R hR P _ P (sub_cand R P) (List.countP_le_length)

/-! ### The least model -/

theorem sub_closeN (R : List Join.JRule) : ∀ k s, Sub s (closeN R k s)
  | 0, _ => fun _ h => h
  | k + 1, s => by
    unfold closeN
    split
    · exact fun _ h => h
    · exact fun x h => sub_closeN R k _ x (sub_growSpec R s x h)

theorem step_closed {R : List Join.JRule} {C : List Fact} (h : (newSpec R C).isEmpty = true) :
    Sub (stepSpec R C) C := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hx
  · by_cases hn : x ∈ C
    · exact hn
    · have : x ∈ newSpec R C := mem_newSpec.mpr ⟨hx, hn⟩
      rw [List.isEmpty_iff.mp h] at this; cases this

theorem closeN_least (R : List Join.JRule) (P Q : List Fact) (hd : Join.DeniedIn R P Q)
    (hQ : Sub (stepSpec R Q) Q) : ∀ k s, Sub P s → Sub s Q → Sub (closeN R k s) Q
  | 0, _, _, hsQ => hsQ
  | k + 1, s, hPs, hsQ => by
    unfold closeN
    split
    · exact hsQ
    · apply closeN_least R P Q hd hQ k
      · exact fun x h => sub_growSpec R s x (hPs x h)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hsQ x hx
        · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
          exact hQ x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr,
            Join.derive_mono_denied hsQ (fun l hl hn v hv => hPs _ (hd r hr l hl hn v hv)) x hdr⟩))

/-- Every fact closing holds is the start's or a rule's consequent. -/
theorem closeN_heads (R : List Join.JRule) : ∀ k s, ∀ x ∈ closeN R k s, x ∈ s ∨ ∃ r ∈ R, x.1 = r.head
  | 0, _, _, hx => Or.inl hx
  | k + 1, s, x, hx => by
    unfold closeN at hx
    split at hx
    · exact Or.inl hx
    · rcases closeN_heads R k _ x hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl hx
        · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
          exact Or.inr ⟨r, hr, (derive_shape hdr).1⟩
      · exact Or.inr hx

theorem closeN_denied (R : List Join.JRule) (hok : Join.DeniedFixed R) (k : Nat) (P : List Fact) :
    Join.DeniedIn R P (closeN R k P) := by
  intro r hr l hl hn v hv
  rcases closeN_heads R k P _ hv with h | ⟨r', hr', he⟩
  · exact h
  · exact absurd he.symm (hok r hr l hl hn r' hr')

theorem closeN_binOn {B : List String} (R : List Join.JRule) (hR : RulesWF R) :
    ∀ k s, BinOn B s → BinOn B (closeN R k s)
  | 0, _, h => h
  | k + 1, s, h => by
    unfold closeN
    split
    · exact h
    · apply closeN_binOn R hR k
      intro f hf hb
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf hb
      · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
        rw [(derive_shape hdr).2, (hR r hr).2]

/-- Closing holds the population, a round adds nothing to it, and it is below every set above the population that a
round leaves as it is and that holds, of each fact type a rule denies, only the population's facts; where no rule
derives a fact type a rule denies, it is such a set itself, and so the rules' least model above the population. -/
theorem close_least (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) :
    Sub P (closeSpec R P) ∧ Sub (stepSpec R (closeSpec R P)) (closeSpec R P) ∧
      (∀ Q, Sub P Q → Join.DeniedIn R P Q → Sub (stepSpec R Q) Q → Sub (closeSpec R P) Q) ∧
      (Join.DeniedFixed R → Join.DeniedIn R P (closeSpec R P)) :=
  ⟨sub_closeN R _ P, step_closed (close_closed R hR P),
    fun Q hPQ hd hQ => closeN_least R P Q hd hQ _ P (fun _ h => h) hPQ,
    fun hok => closeN_denied R hok _ P⟩

/-! ### Closing and the iterate hold the same facts -/

/-- Two populations holding the same facts, in whatever order and however often. -/
def Same (A B : List Fact) : Prop := ∀ x, x ∈ A ↔ x ∈ B

theorem same_refl (A : List Fact) : Same A A := fun _ => Iff.rfl

theorem same_trans {A B C : List Fact} (h1 : Same A B) (h2 : Same B C) : Same A C := fun x => (h1 x).trans (h2 x)

theorem same_symm {A B : List Fact} (h : Same A B) : Same B A := fun x => (h x).symm

/-- A rule derives over a population only by which facts it holds. -/
theorem derive_same {P Q : List Fact} (h : Same P Q) (r : Join.JRule) : Same (Join.derive P r) (Join.derive Q r) :=
  fun x => ⟨fun hx => Join.derive_mono_denied (fun y hy => (h y).mp hy) (fun _ _ _ v hv => (h _).mpr hv) x hx,
    fun hx => Join.derive_mono_denied (fun y hy => (h y).mpr hy) (fun _ _ _ v hv => (h _).mp hv) x hx⟩

theorem stepSpec_same (R : List Join.JRule) {P Q : List Fact} (h : Same P Q) : Same (stepSpec R P) (stepSpec R Q) := by
  intro x
  simp only [stepSpec, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hx | ⟨r, hr, hx⟩)
    · exact Or.inl ((h x).mp hx)
    · exact Or.inr ⟨r, hr, (derive_same h r x).mp hx⟩
  · rintro (hx | ⟨r, hr, hx⟩)
    · exact Or.inl ((h x).mpr hx)
    · exact Or.inr ⟨r, hr, (derive_same h r x).mpr hx⟩

/-- A closing round holds what a round does. -/
theorem grow_step (R : List Join.JRule) (s : List Fact) : Same (growSpec R s) (stepSpec R s) := by
  intro x
  simp only [growSpec, stepSpec, List.mem_append, mem_newSpec, derivedSpec]
  by_cases hx : x ∈ s <;> simp [hx]

theorem iterSpec_same (R : List Join.JRule) {P Q : List Fact} (h : Same P Q) : ∀ k, Same (iterSpec R k P) (iterSpec R k Q)
  | 0 => h
  | k + 1 => stepSpec_same R (iterSpec_same R h k)

theorem iterSpec_succ' (R : List Join.JRule) (s : List Fact) : ∀ k, iterSpec R (k + 1) s = iterSpec R k (stepSpec R s)
  | 0 => rfl
  | k + 1 => by
    show stepSpec R (iterSpec R (k + 1) s) = stepSpec R (iterSpec R k (stepSpec R s))
    rw [iterSpec_succ' R s k]

theorem iterSpec_add (R : List Join.JRule) (s : List Fact) (m : Nat) : ∀ j, iterSpec R (m + j) s = iterSpec R j (iterSpec R m s)
  | 0 => rfl
  | j + 1 => by
    show stepSpec R (iterSpec R (m + j) s) = stepSpec R (iterSpec R j (iterSpec R m s))
    rw [iterSpec_add R s m j]

theorem step_same_of_closed {R : List Join.JRule} {s : List Fact} (h : (newSpec R s).isEmpty = true) :
    Same (stepSpec R s) s := fun x => ⟨fun hx => step_closed h x hx, fun hx => sub_stepSpec R s x hx⟩

theorem iter_closed {R : List Join.JRule} {s : List Fact} (h : Same (stepSpec R s) s) : ∀ k, Same (iterSpec R k s) s
  | 0 => same_refl s
  | k + 1 => same_trans (stepSpec_same R (iter_closed h k)) h

/-- k closing rounds hold what k rounds do. -/
theorem closeN_iter (R : List Join.JRule) : ∀ k s, Same (closeN R k s) (iterSpec R k s)
  | 0, s => same_refl s
  | k + 1, s => by
    unfold closeN
    split
    · rename_i he
      rw [iterSpec_succ']
      exact same_symm (same_trans (iterSpec_same R (step_same_of_closed he) k)
        (iter_closed (step_same_of_closed he) k))
    · rw [iterSpec_succ']
      exact same_trans (closeN_iter R k _) (iterSpec_same R (grow_step R s) k)

/-- From Lemma 1's bound on, closing and the iterate hold the same facts, whatever the rules deny. -/
theorem close_iter (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) (n : Nat) (hn : rounds R P ≤ n) :
    Same (closeSpec R P) (iterSpec R n P) := by
  have h1 := closeN_iter R (rounds R P) P
  have hcl : Same (stepSpec R (iterSpec R (rounds R P) P)) (iterSpec R (rounds R P) P) :=
    same_trans (stepSpec_same R (same_symm h1)) (same_trans (step_same_of_closed (close_closed R hR P)) h1)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [iterSpec_add]
  exact same_trans h1 (same_symm (iter_closed hcl j))

theorem mem_ofType' {P : List Fact} {ft : String} {x : List String} : x ∈ ofType P ft ↔ (ft, x) ∈ P := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, rfl⟩; exact hf
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem ucSpec_nil (P : List Fact) (ft : String) (ks : List Nat) :
    (ucSpec P ft ks).isEmpty = true ↔ ∀ x, (ft, x) ∈ P → ∀ y, (ft, y) ∈ P →
      (x != y && ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = false := by
  simp only [ucSpec, List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_map, mem_ofType']
  constructor
  · intro h x hx y hy
    simpa using h (x, y) ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    simpa using h x hx y hy

theorem mcSpec_nil (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) :
    (mcSpec P plays ft k).isEmpty = true ↔ ∀ fp ∈ plays, ∀ r, (fp.1, r) ∈ P → ∀ x, r[fp.2]? = some x →
      ∃ m, (ft, m) ∈ P ∧ m[k]? = some x := by
  simp only [mcSpec, List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_filterMap, mem_ofType',
    Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
  constructor
  · intro h fp hfp r hr x hx
    exact h x ⟨fp, hfp, r, hr, hx⟩
  · rintro h x ⟨fp, hfp, r, hr, hx⟩
    exact h fp hfp r hr x hx

/-- Whether a population validates depends only on which facts it holds. -/
theorem validSpec_same (S : CSchema) {A B : List Fact} (h : Same A B) : validSpec S A = validSpec S B := by
  have hu : ∀ u ∈ S.ucs, (ucSpec A u.1 u.2).isEmpty = (ucSpec B u.1 u.2).isEmpty := by
    intro u _
    apply Bool.eq_iff_iff.mpr
    rw [ucSpec_nil, ucSpec_nil]
    exact ⟨fun hA x hx y hy => hA x ((h (u.1, x)).mpr hx) y ((h (u.1, y)).mpr hy),
      fun hB x hx y hy => hB x ((h (u.1, x)).mp hx) y ((h (u.1, y)).mp hy)⟩
  have hm : ∀ m ∈ S.mcs, (mcSpec A m.1 m.2.1 m.2.2).isEmpty = (mcSpec B m.1 m.2.1 m.2.2).isEmpty := by
    intro m _
    apply Bool.eq_iff_iff.mpr
    rw [mcSpec_nil, mcSpec_nil]
    constructor
    · intro hA fp hfp r hr x hx
      obtain ⟨w, hw, hwx⟩ := hA fp hfp r ((h _).mpr hr) x hx
      exact ⟨w, (h _).mp hw, hwx⟩
    · intro hB fp hfp r hr x hx
      obtain ⟨w, hw, hwx⟩ := hB fp hfp r ((h _).mp hr) x hx
      exact ⟨w, (h _).mpr hw, hwx⟩
  have e1 : (S.ucs.all fun u => (ucSpec A u.1 u.2).isEmpty) = S.ucs.all fun u => (ucSpec B u.1 u.2).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' u hu' => (hu u hu') ▸ h' u hu',
      fun h' u hu' => (hu u hu').symm ▸ h' u hu'⟩)
  have e2 : (S.mcs.all fun m => (mcSpec A m.1 m.2.1 m.2.2).isEmpty) =
      S.mcs.all fun m => (mcSpec B m.1 m.2.1 m.2.2).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' m hm' => (hm m hm') ▸ h' m hm',
      fun h' m hm' => (hm m hm').symm ▸ h' m hm'⟩)
  simp only [validSpec, e1, e2]

/-- Closing stops at its first closed population: any two numbers of rounds that close s give the same population. -/
theorem closeN_closed_eq (R : List Join.JRule) : ∀ k m s, (newSpec R (closeN R k s)).isEmpty = true →
    (newSpec R (closeN R m s)).isEmpty = true → closeN R k s = closeN R m s
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, s, hk, _ => by simp only [closeN] at hk ⊢; simp [hk]
  | k + 1, 0, s, _, hm => by simp only [closeN] at hm ⊢; simp [hm]
  | k + 1, m + 1, s, hk, hm => by
    unfold closeN at hk hm ⊢
    split
    · rfl
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hk hm ⊢
      exact closeN_closed_eq R k m _ hk hm

/-- Closing is any number of rounds that closes the population: so it may be computed with any such number, the
candidates uncounted. -/
theorem closeSpec_eq (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) (k : Nat)
    (hk : (newSpec R (closeN R k P)).isEmpty = true) : closeSpec R P = closeN R k P :=
  closeN_closed_eq R _ k P (close_closed R hR P) hk

/-! ### Create, closing -/

/-- The commit over ⟨derived population, population⟩: the first and T where it validates, else the second and F. -/
def commitF (S : CSchema) : Form :=
  .cond (.comp (validF S) (.sel 1)) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F))

/-- The population and the input as one population. -/
def joinF : Form := .comp (.prim "concat") (.pair (.sel 1) (.sel 2))

/-- create over ⟨population, input⟩, closing: the population with the input, closed by lambda's WHILE, then the
commit. -/
def createWV (S : CSchema) : V :=
  form "COMP" [(commitF S).toV, form "CONS" [form "COMP" [closeV S.rules, joinF.toV], (Form.sel 1).toV]]

/-- A value as lambda's notation writes it: an atom A, a number N, a sequence S, the empty sequence PHI. -/
partial def vLambda : V → String
  | .s s => s!"A({quote s})"
  | .n k => s!"N({k})"
  | .q xs => if xs.isEmpty then "PHI()" else "S(" ++ ", ".intercalate (xs.toList.map vLambda) ++ ")"

/-- createWV as lambda: written from the value itself, so the text is the object createW_mu is about. -/
def createWLambda (S : CSchema) : String := vLambda (createWV S)

/-- What it answers: the closed population and T where it validates, else the population as it was and F. -/
def createWSpec (S : CSchema) (P I : List Fact) : Obj :=
  let C := closeSpec S.rules (P ++ I)
  if validSpec S C then .q [popObj C, T] else .q [popObj P, F]

/-- createWSpec, computed with k rounds where they close the population and the input. -/
theorem createWSpec_eq (S : CSchema) (hR : RulesWF S.rules) (P I : List Fact) (k : Nat)
    (hk : (newSpec S.rules (closeN S.rules k (P ++ I))).isEmpty = true) :
    createWSpec S P I = let C := closeN S.rules k (P ++ I)
      if validSpec S C then .q [popObj C, T] else .q [popObj P, F] := by
  simp only [createWSpec, closeSpec_eq S.rules hR (P ++ I) k hk]

theorem commit_correct (S : CSchema) (hS : WF S) (C P : List Fact) (h : BinOn S.binFTs C) :
    evF (commitF S) (.q [popObj C, popObj P]) =
      some (if validSpec S C then .q [popObj C, T] else .q [popObj P, F]) := by
  rw [commitF]
  by_cases hv : validSpec S C = true
  · rw [evF_cond_T]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ h, hv]
      rfl
  · rw [evF_cond_F]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ h]
      simp [hv, tv, F]

theorem joinF_correct (P I : List Fact) : evF joinF (.q [popObj P, popObj I]) = some (popObj (P ++ I)) := by
  rw [joinF, evF_comp, evF_pair]
  simp only [evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
  have h1 : ([popObj P, popObj I])[1]? = some (popObj I) := rfl
  rw [h1, Option.bind_some, popObj, popObj, Option.bind_some, evF_prim, prim_concat2, ← List.map_append, ← popObj]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hw : defs["WHILE"]? = none)
include hd hw

/-- Theorem 1, closing, under the mu: lambda's evaluator, running create with WHILE in place of a fixed number of
rounds, commits the closed population where it validates and leaves the population as it was otherwise. -/
theorem createW_mu (S : CSchema) (hS : WF S) (P I : List Fact) (h : BinOn S.binFTs (P ++ I)) :
    Den defs reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV := by
  have hb := hd.base
  have hC := closeV_den (reg := reg) hd hw S.rules hS.2.2 _ (P ++ I) (close_closed S.rules hS.2.2 (P ++ I))
  rw [createWV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ rfl _ _ (joinF_correct P I)]
  simp only [Option.pure_def, Option.bind_some]
  rw [hC, bridge_pure hd (.sel 1) rfl _ (popObj P) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.map_some]
  have hq : V.q #[(popObj (closeSpec S.rules (P ++ I))).toV, (popObj P).toV] =
      (Obj.q [popObj (closeSpec S.rules (P ++ I)), popObj P]).toV := by simp [Obj.toV, Obj.toVL]
  rw [show closeN S.rules (rounds S.rules (P ++ I)) (P ++ I) = closeSpec S.rules (P ++ I) from rfl, hq,
    bridge_pure hd _ (by simp [commitF, Form.usesDedup, validF_noDedup]) _ _
      (commit_correct S hS (closeSpec S.rules (P ++ I)) P (closeN_binOn S.rules hS.2.2 _ _ h))]
  rfl

end mu

end Core
