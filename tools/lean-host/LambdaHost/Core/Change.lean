import LambdaHost.Core.Delta
import LambdaHost.Core.Ground

/-! # What a change leaves of a model

A model holds what was given and what its rules conclude. When what is given changes, a conclusion can only be lost
where a fact it was drawn from is lost, or where a fact now stands that a denied leg of its rule reads; and one can only
be new where a fact it is drawn from is new, or where a fact that stood in its way is gone. So the change is followed
from the changed facts alone (Gupta, Mumick and Subrahmanian 1993, delete and rederive): every conclusion a lost or
newly denied fact supported is doubted (Doubted), the rest is kept (kept), and what is doubted or new is concluded
again from what is left (Settled). What that reaches is the model of what is given now (exact), whatever else the
model holds, and no rule is asked that reads no changed fact.

A rule is read here by its instances (Inst): under one assignment of values, the fact it concludes, the facts it is
drawn from, and those that stand in its way. -/
namespace Core.Change

/-! ## Instances of rules -/

/-- A rule under one assignment: what it concludes, what it is drawn from, and what stands in its way. -/
structure Inst (α : Type) where
  head : α
  body : List α
  stops : α → Prop

section
variable {α : Type}

/-- What follows from the facts given, where nothing given stands in the way. -/
inductive Follows (R : Inst α → Prop) (B : α → Prop) : α → Prop
  | given {x : α} : B x → Follows R B x
  | gives {g : Inst α} : R g → (∀ b ∈ g.body, Follows R B b) → (∀ f, g.stops f → ¬ B f) → Follows R B g.head

variable {R : Inst α → Prop} {B B' O N : α → Prop}

/-- The facts of a model that a change puts in doubt: those given before and not now, and every conclusion drawn from
one of them, or that a fact given only now stands in the way of. -/
structure Doubted (R : Inst α → Prop) (B B' O : α → Prop) : Prop where
  base : ∀ x, B x → ¬ B' x → O x
  lost : ∀ g, R g → (∀ b ∈ g.body, Follows R B b) → (∀ f, g.stops f → ¬ B f) →
    ((∃ b ∈ g.body, O b) ∨ ∃ f, g.stops f ∧ B' f) → O g.head

/-- What no change puts in doubt still follows. -/
theorem kept (h : Doubted R B B' O) {x : α} (hx : Follows R B x) : ¬ O x → Follows R B' x := by
  induction hx with
  | given hb => exact fun ho => .given (Classical.byContradiction fun hn => ho (h.base _ hb hn))
  | gives hg hb hs ih =>
    exact fun ho => .gives hg (fun b hm => ih b hm fun o => ho (h.lost _ hg hb hs (.inl ⟨b, hm, o⟩)))
      fun f hf hB => ho (h.lost _ hg hb hs (.inr ⟨f, hf, hB⟩))

/-- A set that a change is settled in: it holds what is not in doubt and what is given now, what it gives again of the
doubted, and what it concludes from a new fact, or where a fact that stood in the way is gone. -/
structure Settled (R : Inst α → Prop) (B B' O N : α → Prop) : Prop where
  kept : ∀ x, Follows R B x → ¬ O x → N x
  base : ∀ x, B' x → N x
  again : ∀ g, R g → (∀ b ∈ g.body, N b) → (∀ f, g.stops f → ¬ B' f) → O g.head → N g.head
  gained : ∀ g, R g → (∀ b ∈ g.body, N b) → (∀ f, g.stops f → ¬ B' f) →
    ((∃ b ∈ g.body, ¬ Follows R B b) ∨ ∃ f, g.stops f ∧ B f) → N g.head

/-- Where the change is settled, everything that follows now is held. -/
theorem settled (h : Settled R B B' O N) {x : α} (hx : Follows R B' x) : N x := by
  induction hx with
  | given hb => exact h.base _ hb
  | @gives g hg _ hs ih =>
    by_cases hm : Follows R B g.head
    · by_cases ho : O g.head
      · exact h.again g hg ih hs ho
      · exact h.kept _ hm ho
    · refine h.gained g hg ih hs (Classical.byContradiction fun hn => hm (.gives hg (fun b hb => ?_) fun f hf hB => ?_))
      · exact Classical.byContradiction fun hb' => hn (.inl ⟨b, hb, hb'⟩)
      · exact hn (.inr ⟨f, hf, hB⟩)

/-- A change settled by conclusions alone leaves exactly the model of what is given now. -/
theorem exact (h : Settled R B B' O N) (sound : ∀ x, N x → Follows R B' x) (x : α) : N x ↔ Follows R B' x :=
  ⟨sound x, settled h⟩

/-- Nothing follows that is neither given nor concluded by a rule. -/
theorem Follows.of (h : Follows R B x) : B x ∨ ∃ g, R g ∧ g.head = x := by
  cases h with
  | given hb => exact .inl hb
  | gives hg _ _ => exact .inr ⟨_, hg, rfl⟩

theorem Follows.mono {B B' : α → Prop} (h : ∀ x, B x ↔ B' x) (hx : Follows R B x) : Follows R B' x := by
  induction hx with
  | given hb => exact .given ((h _).mp hb)
  | gives hg _ hs ih => exact .gives hg ih fun f hf hB => hs f hf ((h f).mpr hB)

/-! ## Rounds from what is new

What is reached is grown by what each round draws from the facts the round before added, until none is new. -/

/-- One round's new facts: what the step draws, each once, less what is held. -/
def fresh [DecidableEq α] (step : List α → List α → List α) (acc new : List α) : List α :=
  ddS ((step acc new).filter fun x => !decide (x ∈ acc))

def rounds [DecidableEq α] (step : List α → List α → List α) : Nat → List α → List α → List α
  | 0, acc, _ => acc
  | n + 1, acc, new =>
    if new.isEmpty then acc else rounds step n (acc ++ fresh step acc new) (fresh step acc new)

variable [DecidableEq α] {step : List α → List α → List α}

theorem mem_fresh {acc new : List α} {x : α} : x ∈ fresh step acc new ↔ x ∈ step acc new ∧ x ∉ acc := by
  simp [fresh, mem_ddS]

theorem rounds_sub : ∀ (n : Nat) (acc new : List α), ∀ x ∈ acc, x ∈ rounds step n acc new
  | 0, _, _, _, h => h
  | n + 1, acc, new, x, h => by
    unfold rounds
    split
    · exact h
    · exact rounds_sub n _ _ x (List.mem_append_left _ h)

/-- Each fact reached is one held at the start or one drawn, so it has what every drawn fact has. -/
theorem rounds_all {P : α → Prop} (hstep : ∀ acc new, (∀ x ∈ acc, P x) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ step acc new, P x) :
    ∀ (n : Nat) (acc new : List α), (∀ x ∈ acc, P x) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ rounds step n acc new, P x
  | 0, _, _, h, _, x, hx => h x hx
  | n + 1, acc, new, h, hn, x, hx => by
    unfold rounds at hx
    split at hx
    · exact h x hx
    · refine rounds_all hstep n _ _ (fun y hy => ?_) (fun y hy => List.mem_append_right _ hy) x hx
      rcases List.mem_append.mp hy with hy | hy
      · exact h y hy
      · exact hstep acc new h hn y (mem_fresh.mp hy).1

/-- Where every fact that can be reached is one of finitely many, the rounds end, and what holds of the facts held and
the new ones each round, holds at the end with none new. -/
theorem rounds_end {U : List α} (bound : ∀ acc new, (∀ x ∈ acc, x ∈ U) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ step acc new, x ∈ U)
    {I : List α → List α → Prop}
    (keep : ∀ acc new, (∀ x ∈ new, x ∈ acc) → I acc new → I (acc ++ fresh step acc new) (fresh step acc new)) :
    ∀ (n : Nat) (acc new : List α), (U.filter fun x => !decide (x ∈ acc)).length < n → (∀ x ∈ acc, x ∈ U) →
      (∀ x ∈ new, x ∈ acc) → I acc new → I (rounds step n acc new) []
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, acc, new, h, hU, hn, hi => by
    unfold rounds
    split
    · rename_i he
      exact List.isEmpty_iff.mp he ▸ hi
    · have hi' := keep acc new hn hi
      cases hf : fresh step acc new with
      | nil =>
        rw [hf] at hi'
        cases n with
        | zero => exact hi'
        | succ n => unfold rounds; simpa using hi'
      | cons y ys =>
        rw [← hf]
        have hy : y ∈ fresh step acc new := by rw [hf]; exact List.mem_cons_self
        obtain ⟨hys, hya⟩ := mem_fresh.mp hy
        refine rounds_end bound keep n _ _ ?_ (fun x hx => ?_) (fun x hx => List.mem_append_right _ hx) hi'
        · refine Nat.lt_of_lt_of_le ?_ (Nat.lt_succ_iff.mp h)
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          refine countP_lt _ _ U (fun x _ hx => ?_) y (bound acc new hU hn y hys) (by simp [hya]) (by simp [hy])
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
          exact fun hx' => hx (List.mem_append_left _ hx')
        · rcases List.mem_append.mp hx with hx | hx
          · exact hU x hx
          · exact bound acc new hU hn x (mem_fresh.mp hx).1

end

/-! ## The rules of a schema by their instances -/

/-- What stands in the way of a rule under an assignment: a fact that a denied leg says under some assignment that
agrees with it on what the said legs name. -/
def Stops (r : Join.JRule) (σ : Nat → String) (f : Fact) : Prop :=
  ∃ l ∈ negLegs r, ∃ τ : Nat → String, (∀ l' ∈ saidOf r, ∀ i ∈ Join.vars l'.args, τ i = σ i) ∧
    f = (l.ft, l.args.map (Join.ev τ))

/-- A rule under an assignment that passes its comparisons. -/
def instOf (r : Join.JRule) (σ : Nat → String) : Inst Fact where
  head := (r.head, r.out.map (Join.ev σ))
  body := (saidOf r).map fun l => (l.ft, l.args.map (Join.ev σ))
  stops := Stops r σ

/-- An assignment a rule can be read under: its said legs name every value it concludes or compares, and the
comparisons hold. -/
def Reads (r : Join.JRule) (σ : Nat → String) : Prop :=
  Join.Safe { r with legs := saidOf r } ∧ ∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true

/-- The instances of rules. -/
def insts (R : List Join.JRule) (g : Inst Fact) : Prop := ∃ r ∈ R, ∃ σ, Reads r σ ∧ g = instOf r σ

/-- An instance over a population: its said legs are facts of it, and none of it stands in the way. -/
def Fires (P : List Fact) (r : Join.JRule) (σ : Nat → String) : Prop :=
  Reads r σ ∧ (∀ b ∈ (instOf r σ).body, b ∈ P) ∧ ∀ f, Stops r σ f → f ∉ P

theorem saidFirst_of {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hs : Join.Safe { r with legs := saidOf r }) : SaidFirst r (saidOf r) (negLegs r) :=
  ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩

/-- What a rule derives is what its instances conclude. -/
theorem mem_derive_fires {P : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs) {f : Fact} :
    f ∈ Join.derive P r ↔ ∃ σ, Fires P r σ ∧ f = (instOf r σ).head := by
  constructor
  · intro hf
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
    obtain ⟨σ, hb, hn, hc, rfl⟩ := (mem_derive_saidFirst (saidFirst_of hsf hs) f).mp hf
    refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb' => ?_, ?_⟩, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb'
      exact hb l hl
    · rintro f ⟨l, hl, τ, ht, rfl⟩
      exact hn l hl τ ht
  · rintro ⟨σ, ⟨⟨hs, hc⟩, hb, hn⟩, rfl⟩
    exact (mem_derive_saidFirst (saidFirst_of hsf hs) _).mpr ⟨σ,
      fun l hl => hb _ (List.mem_map.mpr ⟨l, hl, rfl⟩), fun l hl τ ht => hn _ ⟨l, hl, τ, ht, rfl⟩, hc, rfl⟩

/-- A fact that stands in the way of a rule is of a fact type the rule denies. -/
theorem Stops.denied {r : Join.JRule} {σ : Nat → String} {f : Fact} (h : Stops r σ f) :
    ∃ l ∈ r.legs, l.neg = true ∧ l.ft = f.1 := by
  obtain ⟨l, hl, _, _, rfl⟩ := h
  exact ⟨l, (List.mem_filter.mp hl).1, negLegs_denied l hl, rfl⟩

/-- Closing facts under rules reaches what follows from them. -/
theorem closed_follows {R : List Join.JRule} (hsf : ∀ r ∈ R, Join.saidFirst r.legs = r.legs) (hf : Join.DeniedFixed R)
    (L : List Fact) (x : Fact) : x ∈ closeSpec R L ↔ Follows (insts R) (· ∈ L) x := by
  have same : ∀ f, (∃ r ∈ R, ∃ l ∈ r.legs, l.neg = true ∧ l.ft = f.1) → (f ∈ closeSpec R L ↔ f ∈ L) := by
    rintro ⟨k, v⟩ ⟨r, hr, l, hl, hn, he⟩
    have := ofType_closeSpec R L (g := k) fun r' hr' h => hf r hr l hl hn r' hr' (h.trans he.symm)
    rw [← mem_ofType, this, mem_ofType]
  constructor
  · intro hx
    have all : ∀ k s, (∀ y ∈ s, Follows (insts R) (· ∈ L) y) → (∀ f, (∃ r ∈ R, ∃ l ∈ r.legs, l.neg = true ∧ l.ft = f.1) →
        (f ∈ L → f ∈ s)) → ∀ y ∈ closeN R k s, Follows (insts R) (· ∈ L) y := by
      intro k
      induction k with
      | zero => exact fun s h _ => h
      | succ k ih =>
        intro s h hd
        unfold closeN
        split
        · exact h
        · refine ih _ (fun y hy => ?_) fun f hf hL => List.mem_append_left _ (hd f hf hL)
          rcases List.mem_append.mp hy with hy | hy
          · exact h y hy
          · obtain ⟨r, hr, hy⟩ := List.mem_flatMap.mp (mem_newSpec.mp hy).1
            obtain ⟨σ, ⟨hrd, hb, hs⟩, rfl⟩ := (mem_derive_fires (hsf r hr)).mp hy
            exact .gives ⟨r, hr, σ, hrd, rfl⟩ (fun b hb' => h b (hb b hb')) fun f hf' hL =>
              hs f hf' (hd f ⟨r, hr, hf'.denied⟩ hL)
    exact all _ L (fun y hy => .given hy) (fun _ _ h => h) x hx
  · intro hx
    induction hx with
    | given hb => exact closeSpec_base R L _ hb
    | @gives g hg _ hs ih =>
      obtain ⟨r, hr, σ, hrd, rfl⟩ := hg
      have hd : (instOf r σ).head ∈ Join.derive (closeSpec R L) r := (mem_derive_fires (hsf r hr)).mpr
        ⟨σ, ⟨hrd, ih, fun f hf' hC => hs f hf' ((same f ⟨r, hr, hf'.denied⟩).mp hC)⟩, rfl⟩
      exact (close_least R L).2.1 _ (mem_stepSpec.mpr (.inr ⟨r, hr, hd⟩))

/-! ## Joins from a changed fact

A rule is joined from the leg a changed fact matches: from a said leg (fromLegs), or from a denied one, read as a said
leg over the changed facts whose values the said legs do not name are its own. -/

/-- A leg's values apart from those a rule names: each its said legs do not bind moved past them. -/
def apart (r : Join.JRule) (n : Nat) (a : Join.Arg) : Join.Arg :=
  match a with
  | .var i => if (saidOf r).any fun l => (Join.vars l.args).contains i then .var i else .var (i + n)
  | .val c => .val c

/-- A number past every variable of a rule. -/
def past (r : Join.JRule) : Nat :=
  1 + maxL ((Join.vars r.out) ++ r.legs.flatMap (fun l => Join.vars l.args) ++ r.cmps.flatMap fun c => Join.vars [c.a, c.b])

/-- The joins of a rule from its denied legs, each from the facts that come to stand in its way or cease to. -/
def fromDenied (r : Join.JRule) : List Join.JRule :=
  if Join.safeB { r with legs := saidOf r } then
    (negLegs r).map fun l => seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩
  else []

/-- Over Q and facts D of it, what a rule derives from D in one of its said legs is what its instances over Q conclude
that are drawn from a fact of D. -/
theorem mem_fromSaid {Q D : List Fact} {r : Join.JRule} (hD : ∀ x ∈ D, x ∈ Q) {f : Fact} :
    f ∈ (fromLegs r).flatMap (Join.deriveFrom Q D) ↔
      ∃ σ, Fires Q r σ ∧ (∃ b ∈ (instOf r σ).body, b ∈ D) ∧ f = (instOf r σ).head := by
  constructor
  · intro hf
    obtain ⟨q, hq, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨hs, l, hl, rfl⟩ := mem_fromLegs.mp hq
    have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
    have sf := fromLeg_saidFirst hl hs
    obtain ⟨σ, hlD, hb, hn, hc, rfl⟩ := deriveFrom_sound sf.1 sf.2.1 sf.2.2.1 hf
    refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb' => ?_, ?_⟩, ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hlD⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      rcases List.mem_cons.mp ((hm x).mpr hx) with rfl | hx
      · exact hD _ hlD
      · exact hb x hx
    · rintro f ⟨x, hx, τ, ht, rfl⟩
      exact hn x hx τ fun y hy => ht y ((hm y).mp hy)
  · rintro ⟨σ, ⟨⟨hs, hc⟩, hb, hn⟩, ⟨b, hb', hbD⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb'
    have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
    refine List.mem_flatMap.mpr ⟨fromLeg r l, mem_fromLegs.mpr ⟨hs, l, hl, rfl⟩, ?_⟩
    exact deriveFrom_complete (fromLeg_saidFirst hl hs) hbD
      (fun x hx => hb _ (List.mem_map.mpr ⟨x, (hm x).mp (List.mem_cons_of_mem _ hx), rfl⟩))
      (fun x hx τ ht => hn _ ⟨x, hx, τ, fun y hy => ht y ((hm y).mpr hy), rfl⟩) hc

theorem le_past_out {r : Join.JRule} {i : Nat} (h : i ∈ Join.vars r.out) : i < past r := by
  have := le_maxL (List.mem_append_left (r.cmps.flatMap fun c => Join.vars [c.a, c.b])
    (List.mem_append_left (r.legs.flatMap fun l => Join.vars l.args) h))
  unfold past; omega

theorem le_past_leg {r : Join.JRule} {l : Join.Leg} (hl : l ∈ r.legs) {i : Nat} (h : i ∈ Join.vars l.args) :
    i < past r := by
  have := le_maxL (List.mem_append_left (r.cmps.flatMap fun c => Join.vars [c.a, c.b])
    (List.mem_append_right (Join.vars r.out)
      (List.mem_flatMap.mpr ⟨l, hl, h⟩ : i ∈ r.legs.flatMap fun l => Join.vars l.args)))
  unfold past; omega

theorem le_past_cmp {r : Join.JRule} {c : Join.Comp} (hc : c ∈ r.cmps) {i : Nat} (h : i ∈ Join.vars [c.a, c.b]) :
    i < past r := by
  have := le_maxL (List.mem_append_right (Join.vars r.out ++ r.legs.flatMap fun l => Join.vars l.args)
    (List.mem_flatMap.mpr ⟨c, hc, h⟩ : i ∈ r.cmps.flatMap fun c => Join.vars [c.a, c.b]))
  unfold past; omega

theorem map_ev_congr {σ τ : Nat → String} {as : List Join.Arg} (h : ∀ i ∈ Join.vars as, σ i = τ i) :
    as.map (Join.ev σ) = as.map (Join.ev τ) := by
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | var i => exact h i (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
  | val c => rfl

theorem bound_iff {r : Join.JRule} {i : Nat} : ((saidOf r).any fun l => (Join.vars l.args).contains i) = true ↔
    ∃ l ∈ saidOf r, i ∈ Join.vars l.args := by
  simp [List.any_eq_true]

/-- Over Q, what a rule derives from facts D in one of its denied legs is what its instances over Q conclude that a
fact of D would stand in the way of. -/
theorem mem_fromDenied {Q D : List Fact} {r : Join.JRule} {f : Fact} :
    f ∈ (fromDenied r).flatMap (Join.deriveFrom Q D) ↔
      ∃ σ, Fires Q r σ ∧ (∃ d ∈ D, Stops r σ d) ∧ f = (instOf r σ).head := by
  have legs : ∀ l ∈ saidOf r, l ∈ r.legs := fun l hl => (List.mem_filter.mp hl).1
  have negs : ∀ l ∈ negLegs r, l ∈ r.legs := fun l hl => (List.mem_filter.mp hl).1
  constructor
  · intro hf
    obtain ⟨q, hq, hf⟩ := List.mem_flatMap.mp hf
    unfold fromDenied at hq
    split at hq
    · rename_i hs
      have hs := (Join.safeB_iff _).mp hs
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      have hm := fun x => (joinOrder_perm (saidOf r).length
        (Join.vars (l.args.map (apart r (past r)))) (saidOf r)).mem_iff (a := x)
      have sf := seedR_saidFirst (s := ⟨l.ft, l.args.map (apart r (past r)), false⟩) hs rfl
      obtain ⟨σ, hlD, hb, hn, hc, rfl⟩ := deriveFrom_sound sf.1 sf.2.1 sf.2.2.1 hf
      refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb' => ?_, ?_⟩, ⟨_, hlD, l, hl, fun i =>
          if (saidOf r).any (fun l => (Join.vars l.args).contains i) then σ i else σ (i + past r), ?_, ?_⟩, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
        exact hb x ((hm x).mpr hx)
      · rintro f ⟨x, hx, τ, ht, rfl⟩
        have := hn x hx (fun i => if past r ≤ i then σ i else τ i) fun y hy i hi => by
          by_cases hp : past r ≤ i
          · simp [hp]
          · simp only [hp, ↓reduceIte]
            rcases List.mem_cons.mp hy with rfl | hy
            · obtain ⟨a, ha, hai⟩ := List.mem_filterMap.mp hi
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              cases a' with
              | val c => simp [apart] at hai
              | var j =>
                by_cases hj : ((saidOf r).any fun l => (Join.vars l.args).contains j) = true
                · simp only [apart, hj, ↓reduceIte, Option.some.injEq] at hai
                  obtain ⟨z, hz, hjz⟩ := bound_iff.mp hj
                  exact ht z hz i (hai ▸ hjz)
                · simp only [apart, hj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hai
                  omega
            · exact ht y ((hm y).mp hy) i hi
        rw [map_ev_congr (τ := τ) fun i hi => by
          have := le_past_leg (negs x hx) hi
          simp [Nat.not_le.mpr this]] at this
        exact this
      · intro x hx i hi
        have : ((saidOf r).any fun l => (Join.vars l.args).contains i) = true := bound_iff.mpr ⟨x, hx, hi⟩
        simp only [this, ↓reduceIte]
      · simp only [List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        cases a with
        | val c => rfl
        | var j => simp only [Function.comp_apply, apart]; split <;> simp_all [Join.ev]
    · cases hq
  · rintro ⟨σ, ⟨⟨hs, hc⟩, hb, hn⟩, ⟨d, hd, l, hl, τ, ht, rfl⟩, rfl⟩
    refine List.mem_flatMap.mpr ⟨seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩, ?_, ?_⟩
    · unfold fromDenied
      rw [ite_eq_left ((Join.safeB_iff _).mpr hs)]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    have hm := fun x => (joinOrder_perm (saidOf r).length
      (Join.vars (l.args.map (apart r (past r)))) (saidOf r)).mem_iff (a := x)
    let ρ : Nat → String := fun i => if past r ≤ i then τ (i - past r) else σ i
    have small : ∀ i, i < past r → ρ i = σ i := fun i h => by simp [ρ, Nat.not_le.mpr h]
    have hout : r.out.map (Join.ev ρ) = r.out.map (Join.ev σ) :=
      map_ev_congr fun i hi => small i (le_past_out hi)
    show (r.head, r.out.map (Join.ev σ)) ∈ _
    rw [← hout]
    refine deriveFrom_complete (q := seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩) (σ := ρ)
      (seedR_saidFirst hs rfl) ?_ ?_ ?_ ?_
    · have : (l.args.map (apart r (past r))).map (Join.ev ρ) = l.args.map (Join.ev τ) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        cases a with
        | val c => rfl
        | var j =>
          have hj : j ∈ Join.vars l.args := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
          simp only [Function.comp_apply, apart]
          split
          · rename_i hb'
            obtain ⟨z, hz, hjz⟩ := bound_iff.mp hb'
            show ρ j = τ j
            rw [small j (le_past_leg (negs l hl) hj), ht z hz j hjz]
          · show ρ (j + past r) = τ j
            simp [ρ]
      rw [this]; exact hd
    · intro x hx
      have hx := (hm x).mp hx
      rw [map_ev_congr (τ := σ) fun i hi => small i (le_past_leg (legs x hx) hi)]
      exact hb _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro x hx υ hυ
      refine hn _ ⟨x, hx, υ, fun y hy i hi => ?_, rfl⟩
      rw [hυ y (List.mem_cons_of_mem _ ((hm y).mpr hy)) i hi, small i (le_past_leg (legs y hy) hi)]
    · intro c hcm
      have h2 := hc c hcm
      have ha : Join.ev ρ c.a = Join.ev σ c.a := by
        have := map_ev_congr (as := [c.a]) (σ := ρ) (τ := σ) fun i hi => small i (le_past_cmp (r := r) hcm (Join.vars_pair hi))
        simpa using this
      have hb' : Join.ev ρ c.b = Join.ev σ c.b := by
        have := map_ev_congr (as := [c.b]) (σ := ρ) (τ := σ) fun i hi => small i (le_past_cmp (r := r) hcm (Join.vars_pair' hi))
        simpa using this
      rw [ha, hb']; exact h2

/-! ## What is proved of a followed change -/

/-- A change is followed from the changed facts alone, and what that leaves is the model of what is given now.
Closing given facts under rules whose denied fact types they do not conclude reaches what follows from them, no more
(closes). Where a change puts in doubt what a lost or newly denied fact supported (Doubted), the rest still follows
(rest); and a set that holds the rest, what is given now, and what the rules conclude again of the doubted or newly
from a changed fact (Settled), each of which follows, is that model (model). The conclusions drawn from changed facts
are those of the joins that start at them, from a said leg (said) or a denied one (denied). And rounds that draw from
the facts the round before added keep what they hold (held), add nothing but what is drawn (drawn), and end with
nothing new where only finitely many facts can be reached (ends). -/
structure Correct : Prop where
  closes : ∀ (R : List Join.JRule), (∀ r ∈ R, Join.saidFirst r.legs = r.legs) → Join.DeniedFixed R →
    ∀ (L : List Fact) (x : Fact), x ∈ closeSpec R L ↔ Follows (insts R) (· ∈ L) x
  rest : ∀ (R : Inst Fact → Prop) (B B' O : Fact → Prop), Doubted R B B' O → ∀ x, Follows R B x → ¬ O x → Follows R B' x
  model : ∀ (R : Inst Fact → Prop) (B B' O N : Fact → Prop), Settled R B B' O N → (∀ x, N x → Follows R B' x) →
    ∀ x, N x ↔ Follows R B' x
  origin : ∀ (R : Inst Fact → Prop) (B : Fact → Prop) (x : Fact), Follows R B x → B x ∨ ∃ g, R g ∧ g.head = x
  same : ∀ (R : Inst Fact → Prop) (B B' : Fact → Prop), (∀ x, B x ↔ B' x) → ∀ x, Follows R B x → Follows R B' x
  said : ∀ (Q D : List Fact) (r : Join.JRule), (∀ x ∈ D, x ∈ Q) → ∀ f,
    f ∈ (fromLegs r).flatMap (Join.deriveFrom Q D) ↔
      ∃ σ, Fires Q r σ ∧ (∃ b ∈ (instOf r σ).body, b ∈ D) ∧ f = (instOf r σ).head
  denied : ∀ (Q D : List Fact) (r : Join.JRule) (f : Fact), f ∈ (fromDenied r).flatMap (Join.deriveFrom Q D) ↔
    ∃ σ, Fires Q r σ ∧ (∃ d ∈ D, Stops r σ d) ∧ f = (instOf r σ).head
  held : ∀ {α : Type} [DecidableEq α] (step : List α → List α → List α) n acc new, ∀ x ∈ acc, x ∈ rounds step n acc new
  drawn : ∀ {α : Type} [DecidableEq α] (step : List α → List α → List α) (P : α → Prop),
    (∀ acc new, (∀ x ∈ acc, P x) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ step acc new, P x) →
    ∀ n acc new, (∀ x ∈ acc, P x) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ rounds step n acc new, P x
  ends : ∀ {α : Type} [DecidableEq α] (step : List α → List α → List α) (U : List α),
    (∀ acc new, (∀ x ∈ acc, x ∈ U) → (∀ x ∈ new, x ∈ acc) → ∀ x ∈ step acc new, x ∈ U) →
    ∀ I : List α → List α → Prop,
      (∀ acc new, (∀ x ∈ new, x ∈ acc) → I acc new → I (acc ++ fresh step acc new) (fresh step acc new)) →
      ∀ n acc new, (U.filter fun x => !decide (x ∈ acc)).length < n → (∀ x ∈ acc, x ∈ U) → (∀ x ∈ new, x ∈ acc) →
        I acc new → I (rounds step n acc new) []

theorem correct : Correct where
  closes _ hsf hf L x := closed_follows hsf hf L x
  rest _ _ _ _ h _ hx := kept h hx
  model _ _ _ _ _ h sound x := exact h sound x
  origin _ _ _ h := h.of
  same _ _ _ h _ hx := hx.mono h
  said _ _ _ hD _ := mem_fromSaid hD
  denied _ _ _ _ := mem_fromDenied
  held _ n acc new := rounds_sub n acc new
  drawn _ _ hstep n acc new := rounds_all hstep n acc new
  ends _ _ bound _ keep n acc new := rounds_end bound keep n acc new

end Core.Change
