import LambdaHost.Core.Change

/-! # A level of a change, as the definitions of an app settle it

The program follows a change level by level (Core/ChangeForms.lean): it asks the definitions of an app what the changed
facts put in doubt, follows that to its end, asks what of it still stands, and follows what is new. Family says what those
definitions answer, and Family.level what a level makes of the answers. Where they answer what the rules say (Level), the
facts that are then held are the model of what is given now (level_model), and the facts lost and gained are those that
the two models differ in, no more and no fewer (level_lost, level_gained). -/
namespace Core.Change

/-- What is lost and gained so far, over what a store holds. -/
abbrev St := List Fact × List Fact

def gainedOf (gained L G : List Fact) : List Fact := gained.filter (fun f => !decide (f ∈ L)) ++ G

/-- A state after facts are lost and gained. -/
def St.after (S : St) (L G : List Fact) : St := (S.1 ++ L, gainedOf S.2 L G)

/-- Whether a fact is held in a state of a store. -/
def St.holds (db : Fact → Prop) (S : St) (x : Fact) : Prop := (db x ∧ x ∉ S.1) ∨ x ∈ S.2

theorem holds_after {db : Fact → Prop} {S : St} {L G : List Fact} {x : Fact} :
    (S.after L G).holds db x ↔ (S.holds db x ∧ x ∉ L) ∨ x ∈ G := by
  simp only [St.holds, St.after, gainedOf, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
    · exact .inl ⟨.inl ⟨h1, fun h => h2 (.inl h)⟩, fun h => h2 (.inr h)⟩
    · exact .inl ⟨.inr h1, h2⟩
    · exact .inr h
  · rintro (⟨⟨h1, h2⟩ | h1, h3⟩ | h)
    · exact .inl ⟨h1, fun h => h.elim h2 h3⟩
    · exact .inr (.inl ⟨h1, h3⟩)
    · exact .inr (.inr h)

theorem rounds_once {step : List Fact → List Fact → List Fact} : ∀ (n : Nat) (acc new : List Fact), acc.Nodup → (rounds step n acc new).Nodup
  | 0, _, _, h => h
  | n + 1, acc, new, h => by
    unfold rounds
    split
    · exact h
    · refine rounds_once n _ _ (List.nodup_append.mpr ⟨h, nodup_ddS _, ?_⟩)
      rintro a ha b hb rfl
      exact (mem_fresh.mp hb).2 ha

theorem holds_more {db : Fact → Prop} {S : St} {acc : List Fact} {x : Fact} :
    St.holds db (S.1, S.2 ++ acc) x ↔ S.holds db x ∨ x ∈ acc := by
  simp only [St.holds, List.mem_append, or_assoc]

/-- What the definitions of an app answer: for facts and a state, and the ones a level asks at its stage too. -/
structure Family where
  froms : Nat → St → List Fact → List Fact
  against : Nat → St → List Fact → List Fact
  again : St → List Fact → List Fact
  held : St → List Fact → List Fact
  fold : St → List Fact → List Fact

namespace Family
variable (A : Family)

/-- What a change puts in doubt: what was drawn from a fact lost, and where one gained stands in the way. -/
def doubts (s : Nat) (S : St) (L G : List Fact) : List Fact := A.froms s S L ++ A.against s S G

/-- What a change gives: what is drawn from a fact gained, and where one lost stood in the way. -/
def draws (s : Nat) (S : St) (L G : List Fact) : List Fact := A.doubts s S G L
end Family

/-- What is drawn of facts and not held yet. -/
def gives (call held : List Fact → List Fact → List Fact) (acc new : List Fact) : List Fact :=
  (ddS (call acc new)).filter fun f => !decide (f ∈ held acc (ddS (call acc new)))

/-- What a level settles, from what its folds had before (F0) and have after (F1): what it doubts to the end, what still
stands or is new to its end, and ⟨lost, gained, changed⟩. -/
def Family.doubted (A : Family) (n t : Nat) (S : St) (L G own F0 F1 : List Fact) : List Fact :=
  let first := ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G))
  rounds (fun _ N => A.froms t S N) n first first

def Family.stands (A : Family) (t : Nat) (SL : St) (L G D F0 F1 : List Fact) : List Fact :=
  ddS (F1.filter (fun f => !decide (f ∈ F0)) ++ (A.again SL D ++ A.draws t SL L G))

def Family.standing (A : Family) (n t : Nat) (SL : St) (L G D F0 F1 : List Fact) : List Fact :=
  let stands := A.stands t SL L G D F0 F1
  let new := stands.filter fun f => !decide (f ∈ A.held SL stands)
  rounds (gives (fun acc => A.froms t (SL.1, SL.2 ++ acc)) fun acc => A.held (SL.1, SL.2 ++ acc)) n new new

def Family.settle (A : Family) (n t : Nat) (S : St) (L G own F0 F1 : List Fact) : List Fact × List Fact × List Fact :=
  let D := A.doubted n t S L G own F0 F1
  let W := A.standing n t ((S.after L G).after D []) L G D F0 F1
  let lost := D.filter fun f => !decide (f ∈ W)
  let gained := W.filter fun f => !decide (f ∈ D)
  (ddS (L.filter (fun f => !decide (f ∈ W)) ++ lost), G ++ gained, lost ++ gained)

/-- What a level settles, with its folds of the groups that the change touches. `s` is the stage of its folds and `t` that
of its rules. -/
def Family.level (A : Family) (n s t : Nat) (S : St) (L G own : List Fact) : List Fact × List Fact × List Fact :=
  let touched := ddS (A.doubts s S L G ++ A.draws s (S.after L G) L G)
  A.settle n t S L G own (A.fold S touched) (A.fold (S.after L G) touched)

/-- A rule under an assignment that holds in a state. -/
def FiresIn (R : Inst Fact → Prop) (H : Fact → Prop) (g : Inst Fact) : Prop :=
  R g ∧ (∀ b ∈ g.body, H b) ∧ ∀ f, g.stops f → ¬ H f

/-- **What a level starts from.** R are the rules of the level under their assignments, B what was given to it before the
change and B' what is given now: the facts of the levels below, what its folds have, and what is entered. S is the state
before the change, L and G what is lost and gained so far, own what of the lost is of fact types that the level concludes
too. And the definitions answer what the rules say. -/
structure Level (A : Family) (db : Fact → Prop) (t : Nat) (R : Inst Fact → Prop) (B B' : Fact → Prop) (S : St)
    (L G own F0 F1 U : List Fact) : Prop where
  /-- Before the change the store holds the model. -/
  before : ∀ x, S.holds db x ↔ Follows R B x
  given : ∀ x, B' x → S.holds db x ∨ x ∈ G ∨ x ∈ F1 ∧ x ∉ F0
  lost : ∀ x, B x → ¬ B' x → x ∈ L ∨ x ∈ F0 ∧ x ∉ F1
  gained : ∀ x ∈ G, B' x ∧ ¬ S.holds db x
  folded : ∀ x ∈ F1, B' x
  unfolded : ∀ x ∈ F0, S.holds db x
  gone : ∀ x ∈ L, S.holds db x ∧ (x ∈ own ∨ ¬ B' x ∧ ¬ ∃ g, R g ∧ g.head = x)
  ours : ∀ x ∈ own, x ∈ L
  /-- What stands in the way of a rule is of a level below: no rule or fold of this level concludes it. -/
  below : ∀ g, R g → ∀ f, g.stops f → f ∉ own ∧ f ∉ F0 ∧ f ∉ F1 ∧ ∀ g', R g' → g'.head ≠ f
  froms : ∀ S N, (∀ x ∈ N, St.holds db S x) → ∀ x,
    x ∈ A.froms t S N ↔ ∃ g, FiresIn R (S.holds db) g ∧ (∃ b ∈ g.body, b ∈ N) ∧ g.head = x
  against : ∀ S N x, x ∈ A.against t S N ↔ ∃ g, FiresIn R (St.holds db S) g ∧ (∃ f ∈ N, g.stops f) ∧ g.head = x
  again : ∀ D x, (∀ x ∈ D, x ∈ own ∨ x ∈ F0 ∨ ∃ g, R g ∧ g.head = x) → (∀ x ∈ D, S.holds db x) → (∀ y, ((S.after L G).after D []).holds db y → Follows R B' y) →
    (x ∈ A.again ((S.after L G).after D []) D ↔
      x ∈ D ∧ (B' x ∨ ∃ g, FiresIn R (((S.after L G).after D []).holds db) g ∧ g.head = x))
  held : ∀ S N x, x ∈ A.held S N ↔ x ∈ N ∧ St.holds db S x
  /-- Finitely many facts can be reached: what is concluded of facts of U, over a state that gained only such, is in U. -/
  reach : ∀ (S' : St) N, (∀ x ∈ S'.2, x ∈ U) → (∀ x ∈ N, x ∈ U) → (∀ x ∈ A.froms t S' N, x ∈ U) ∧ ∀ x ∈ A.against t S' N, x ∈ U
  inU : (∀ x ∈ S.2, x ∈ U) ∧ (∀ x ∈ L, x ∈ U) ∧ (∀ x ∈ G, x ∈ U) ∧ (∀ x ∈ F0, x ∈ U) ∧ ∀ x ∈ F1, x ∈ U

namespace Level
variable {A : Family} {db : Fact → Prop} {t : Nat} {R : Inst Fact → Prop} {B B' : Fact → Prop} {S : St}
  {L G own F0 F1 U : List Fact} (h : Level A db t R B B' S L G own F0 F1 U)
include h

/-- The facts that a level concludes. -/
def Here (R : Inst Fact → Prop) (own F0 F1 : List Fact) (x : Fact) : Prop :=
  x ∈ own ∨ x ∈ F0 ∨ x ∈ F1 ∨ ∃ g, R g ∧ g.head = x

theorem stop_here {g : Inst Fact} (hg : R g) {f : Fact} (hf : g.stops f) : ¬ Here R own F0 F1 f := by
  obtain ⟨a, b, c, d⟩ := h.below g hg f hf
  rintro (k | k | k | ⟨g', k1, k2⟩)
  · exact a k
  · exact b k
  · exact c k
  · exact d g' k1 k2

/-- Of what stands in the way of a rule, a state holds what is given. -/
theorem stop_before {g : Inst Fact} (hg : R g) {f : Fact} (hf : g.stops f) : S.holds db f ↔ B f := by
  refine (h.before f).trans ⟨fun k => ?_, .given⟩
  rcases k.of with k | ⟨g', k1, k2⟩
  · exact k
  · exact absurd k2 ((h.below g hg f hf).2.2.2 g' k1)

theorem fires_before {g : Inst Fact} (hg : FiresIn R (S.holds db) g) : S.holds db g.head :=
  (h.before _).mpr (.gives hg.1 (fun b hb => (h.before b).mp (hg.2.1 b hb)) fun f hf k => hg.2.2 f hf ((h.stop_before hg.1 hf).mpr k))

omit h in
theorem mem_first {x : Fact} : x ∈ ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G)) ↔
    x ∈ own ∨ (x ∈ F0 ∧ x ∉ F1) ∨ x ∈ A.froms t S L ∨ x ∈ A.against t S G := by
  simp [mem_ddS, Family.doubts]

/-- All that is doubted was held, and the level concludes it. -/
theorem doubted_all (n : Nat) : ∀ x ∈ A.doubted n t S L G own F0 F1, S.holds db x ∧ (x ∈ own ∨ x ∈ F0 ∨ ∃ g, R g ∧ g.head = x) := by
  have start : ∀ x ∈ ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G)),
      S.holds db x ∧ (x ∈ own ∨ x ∈ F0 ∨ ∃ g, R g ∧ g.head = x) := by
    intro x hx
    rcases mem_first.mp hx with k | k | k | k
    · exact ⟨(h.gone x (h.ours x k)).1, .inl k⟩
    · exact ⟨h.unfolded x k.1, .inr (.inl k.1)⟩
    · obtain ⟨g, hg, _, rfl⟩ := (h.froms S L (fun x hx => (h.gone x hx).1) x).mp k
      exact ⟨h.fires_before hg, .inr (.inr ⟨g, hg.1, rfl⟩)⟩
    · obtain ⟨g, hg, _, rfl⟩ := (h.against S G x).mp k
      exact ⟨h.fires_before hg, .inr (.inr ⟨g, hg.1, rfl⟩)⟩
  refine rounds_all (fun acc new ha hn x hx => ?_) n _ _ start fun _ k => k
  obtain ⟨g, hg, _, rfl⟩ := (h.froms S new (fun y hy => (ha y (hn y hy)).1) x).mp hx
  exact ⟨h.fires_before hg, .inr (.inr ⟨g, hg.1, rfl⟩)⟩

theorem first_in : ∀ x ∈ ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G)), x ∈ U := by
  intro x hx
  obtain ⟨uS, uL, uG, u0, _⟩ := h.inU
  rcases mem_first.mp hx with k | k | k | k
  · exact uL x (h.ours x k)
  · exact u0 x k.1
  · exact (h.reach S L uS uL).1 x k
  · exact (h.reach S G uS uG).2 x k

theorem doubted_in (n : Nat) : ∀ x ∈ A.doubted n t S L G own F0 F1, x ∈ U :=
  rounds_all (fun _ new ha hn => (h.reach S new h.inU.1 fun y hy => ha y (hn y hy)).1) n _ _ h.first_in fun _ k => k

/-- And what is drawn from it is doubted too. -/
theorem doubted_closed {g : Inst Fact} (hg : FiresIn R (S.holds db) g) {b : Fact} (hb : b ∈ g.body)
    (hd : b ∈ A.doubted (U.length + 1) t S L G own F0 F1) : g.head ∈ A.doubted (U.length + 1) t S L G own F0 F1 := by
  have start : ∀ x ∈ ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G)), S.holds db x := fun x hx =>
    (h.doubted_all 0 x hx).1
  have all := rounds_end (step := fun _ N => A.froms t S N) (U := U) (fun acc new ha hn => (h.reach S new h.inU.1 fun y hy => ha y (hn y hy)).1)
    (I := fun acc new => (∀ x ∈ acc, S.holds db x) ∧ ∀ g, FiresIn R (S.holds db) g → (∃ b ∈ g.body, b ∈ acc ∧ b ∉ new) → g.head ∈ acc)
    (fun acc new hn hi => by
      refine ⟨fun x hx => ?_, fun g hg ⟨b, hb, k, kn⟩ => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hi.1 x hx
        · obtain ⟨g, hg, _, rfl⟩ := (h.froms S new (fun y hy => hi.1 y (hn y hy)) x).mp (mem_fresh.mp hx).1
          exact h.fires_before hg
      · rcases List.mem_append.mp k with k | k
        · by_cases hnew : b ∈ new
          · have : g.head ∈ A.froms t S new := (h.froms S new (fun y hy => hi.1 y (hn y hy)) _).mpr ⟨g, hg, ⟨b, hb, hnew⟩, rfl⟩
            by_cases hacc : g.head ∈ acc
            · exact List.mem_append_left _ hacc
            · exact List.mem_append_right _ (mem_fresh.mpr ⟨this, hacc⟩)
          · exact List.mem_append_left _ (hi.2 g hg ⟨b, hb, k, hnew⟩)
        · exact absurd k kn)
    (U.length + 1) _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) h.first_in (fun _ k => k)
    ⟨start, fun g _ ⟨b, _, k, kn⟩ => absurd k kn⟩
  exact all.2 g hg ⟨b, hb, hd, List.not_mem_nil⟩

omit h in
theorem first_doubted (n : Nat) {x : Fact} (hx : x ∈ own ∨ (x ∈ F0 ∧ x ∉ F1) ∨ x ∈ A.froms t S L ∨ x ∈ A.against t S G) :
    x ∈ A.doubted n t S L G own F0 F1 :=
  rounds_sub _ _ _ x (mem_first.mpr hx)

/-- **What a level doubts is what the change puts in doubt.** -/
theorem doubts : Doubted R B B' (fun x => x ∈ L ∨ x ∈ A.doubted (U.length + 1) t S L G own F0 F1) where
  base x hb hn := by
    rcases h.lost x hb hn with k | k
    · exact .inl k
    · exact .inr (first_doubted _ (.inr (.inl k)))
  lost g hg hb hs := by
    have fires : FiresIn R (S.holds db) g :=
      ⟨hg, fun b k => (h.before b).mpr (hb b k), fun f k hf => hs f k ((h.stop_before hg k).mp hf)⟩
    rintro (⟨b, k, hL | hD⟩ | ⟨f, k, hf⟩)
    · exact .inr (first_doubted _ (.inr (.inr (.inl ((h.froms S L (fun x hx => (h.gone x hx).1) _).mpr ⟨g, fires, ⟨b, k, hL⟩, rfl⟩)))))
    · exact .inr (h.doubted_closed fires k hD)
    · have hG : f ∈ G := by
        rcases h.given f hf with c | c | c
        · exact absurd ((h.stop_before hg k).mp c) (hs f k)
        · exact c
        · exact absurd c.1 (h.below g hg f k).2.2.1
      exact .inr (first_doubted _ (.inr (.inr (.inr ((h.against S G _).mpr ⟨g, fires, ⟨f, hG, k⟩, rfl⟩)))))

/-! What still stands or is new. -/

/-- The state without what is doubted. -/
theorem holds_left {n : Nat} {x : Fact} : ((S.after L G).after (A.doubted n t S L G own F0 F1) []).holds db x ↔
    (S.holds db x ∧ x ∉ L ∧ x ∉ A.doubted n t S L G own F0 F1) ∨ x ∈ G := by
  rw [holds_after, holds_after]
  constructor
  · rintro (⟨⟨a, b⟩ | a, c⟩ | a)
    · exact .inl ⟨a, b, c⟩
    · exact .inr a
    · exact absurd a List.not_mem_nil
  · rintro (⟨a, b, c⟩ | a)
    · exact .inl ⟨.inl ⟨a, b⟩, c⟩
    · exact .inl ⟨.inr a, fun k => (h.gained x a).2 (h.doubted_all n x k).1⟩

theorem left_follows {x : Fact} (hx : ((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []).holds db x) : Follows R B' x := by
  rcases h.holds_left.mp hx with ⟨a, b, c⟩ | a
  · exact kept h.doubts ((h.before x).mp a) fun k => k.elim b c
  · exact .given (h.gained x a).1

/-- Of what stands in the way of a rule, the state without what is doubted holds what is given now. -/
theorem stop_left {g : Inst Fact} (hg : R g) {f : Fact} (hf : g.stops f) :
    ((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []).holds db f ↔ B' f := by
  have no := h.stop_here hg hf
  rw [h.holds_left]
  constructor
  · rintro (⟨a, b, c⟩ | a)
    · refine Classical.byContradiction fun k => ?_
      rcases h.lost f ((h.stop_before hg hf).mp a) k with k | k
      · exact b k
      · exact no (.inr (.inl k.1))
    · exact (h.gained f a).1
  · intro k
    rcases h.given f k with c | c | c
    · refine .inl ⟨c, fun l => ?_, fun d => ?_⟩
      · rcases (h.gone f l).2 with o | o
        · exact no (.inl o)
        · exact o.1 k
      · rcases (h.doubted_all _ f d).2 with o | o | o
        · exact no (.inl o)
        · exact no (.inr (.inl o))
        · exact no (.inr (.inr (.inr o)))
    · exact .inr c
    · exact absurd (.inr (.inr (.inl c.1))) no

/-- What the level gives is concluded by it. -/
theorem fires_now {acc : List Fact} (ha : ∀ x ∈ acc, Follows R B' x ∧ Here R own F0 F1 x) {g : Inst Fact}
    (hg : FiresIn R (fun x => ((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []).holds db x ∨ x ∈ acc) g) :
    Follows R B' g.head ∧ Here R own F0 F1 g.head := by
  refine ⟨.gives hg.1 (fun b hb => ?_) fun f hf k => hg.2.2 f hf (.inl ((h.stop_left hg.1 hf).mpr k)), .inr (.inr (.inr ⟨g, hg.1, rfl⟩))⟩
  rcases hg.2.1 b hb with k | k
  · exact h.left_follows k
  · exact (ha b k).1

theorem mem_stands {x : Fact} : x ∈ A.stands t ((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []) L G (A.doubted (U.length + 1) t S L G own F0 F1) F0 F1 ↔
    (x ∈ F1 ∧ x ∉ F0) ∨ (x ∈ A.doubted (U.length + 1) t S L G own F0 F1 ∧ (B' x ∨ ∃ g, FiresIn R
        (((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []).holds db) g ∧ g.head = x)) ∨
      (∃ g, FiresIn R (((S.after L G).after (A.doubted (U.length + 1) t S L G own F0 F1) []).holds db) g ∧
        ((∃ b ∈ g.body, b ∈ G) ∨ ∃ f ∈ L, g.stops f) ∧ g.head = x) := by
  rw [Family.stands, mem_ddS, List.mem_append, List.mem_append, h.again _ x (fun y hy => (h.doubted_all _ y hy).2) (fun y hy => (h.doubted_all _ y hy).1) fun _ hy => h.left_follows hy, Family.draws, Family.doubts, List.mem_append,
    h.froms _ G (fun y hy => h.holds_left.mpr (.inr hy)), h.against, List.mem_filter]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro (⟨g, a, b, c⟩ | ⟨g, a, b, c⟩)
    · exact ⟨g, a, .inl b, c⟩
    · exact ⟨g, a, .inr b, c⟩
  · rintro ⟨g, a, b | b, c⟩
    · exact .inl ⟨g, a, b, c⟩
    · exact .inr ⟨g, a, b, c⟩

end Level

/-- What stands again and what is new, of a level. -/
abbrev Level.D (A : Family) (t : Nat) (S : St) (L G own F0 F1 U : List Fact) : List Fact := A.doubted (U.length + 1) t S L G own F0 F1
abbrev Level.left (A : Family) (t : Nat) (S : St) (L G own F0 F1 U : List Fact) : St := (S.after L G).after (Level.D A t S L G own F0 F1 U) []
abbrev Level.W (A : Family) (t : Nat) (S : St) (L G own F0 F1 U : List Fact) : List Fact :=
  A.standing (U.length + 1) t (Level.left A t S L G own F0 F1 U) L G (Level.D A t S L G own F0 F1 U) F0 F1

namespace Level
variable {A : Family} {db : Fact → Prop} {t : Nat} {R : Inst Fact → Prop} {B B' : Fact → Prop} {S : St}
  {L G own F0 F1 U : List Fact} (h : Level A db t R B B' S L G own F0 F1 U)
include h

theorem mem_gives {acc new : List Fact} (hn : ∀ x ∈ new, x ∈ acc) {x : Fact} :
    x ∈ gives (fun acc => A.froms t ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc))
        (fun acc => A.held ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc)) acc new ↔
      (∃ g, FiresIn R (fun x => (left A t S L G own F0 F1 U).holds db x ∨ x ∈ acc) g ∧ (∃ b ∈ g.body, b ∈ new) ∧ g.head = x) ∧
        ¬ ((left A t S L G own F0 F1 U).holds db x ∨ x ∈ acc) := by
  have e : (St.holds db ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc)) =
      fun x => (left A t S L G own F0 F1 U).holds db x ∨ x ∈ acc := funext fun x => propext holds_more
  have m : x ∈ ddS (A.froms t ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc) new) ↔ _ :=
    mem_ddS.trans (h.froms _ new (fun y hy => holds_more.mpr (.inr (hn y hy))) x)
  rw [e] at m
  rw [gives, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, h.held, e, m]
  exact and_congr_right fun k => not_congr (and_iff_right k)

/-- Those of them not held yet, the first new ones. -/
abbrev news (A : Family) (t : Nat) (S : St) (L G own F0 F1 U : List Fact) : List Fact :=
  (A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1).filter fun f => !decide (f ∈ A.held (left A t S L G own F0 F1 U) (A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1))

theorem new_all : ∀ x ∈ (A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1), Follows R B' x ∧ Here R own F0 F1 x := by
  intro x hx
  have fires : ∀ g, FiresIn R ((left A t S L G own F0 F1 U).holds db) g → Follows R B' g.head ∧ Here R own F0 F1 g.head := fun g k =>
    h.fires_now (acc := []) (fun _ k => absurd k List.not_mem_nil) ⟨k.1, fun b hb => .inl (k.2.1 b hb), fun f hf c => k.2.2 f hf
      (c.resolve_right List.not_mem_nil)⟩
  rcases h.mem_stands.mp hx with k | ⟨k, c | ⟨g, c, rfl⟩⟩ | ⟨g, c, _, rfl⟩
  · exact ⟨.given (h.folded x k.1), .inr (.inr (.inl k.1))⟩
  · refine ⟨.given c, ?_⟩
    rcases (h.doubted_all _ x k).2 with o | o | o
    · exact .inl o
    · exact .inr (.inl o)
    · exact .inr (.inr (.inr o))
  · exact fires g c
  · exact fires g c

/-- All that a level gives follows now, and the level concludes it. -/
theorem standing_all : ∀ x ∈ W A t S L G own F0 F1 U, Follows R B' x ∧ Here R own F0 F1 x := by
  refine rounds_all (fun acc new ha hn x hx => ?_) _ _ _ (fun x hx => h.new_all x (List.mem_filter.mp hx).1) fun _ k => k
  obtain ⟨⟨g, hg, _, rfl⟩, _⟩ := (h.mem_gives hn).mp hx
  exact h.fires_now ha hg

/-- And none of it was held without what is doubted. -/
theorem new_fresh : ∀ x ∈ W A t S L G own F0 F1 U, ¬ (left A t S L G own F0 F1 U).holds db x := by
  have all := rounds_all (P := fun x => (Follows R B' x ∧ Here R own F0 F1 x) ∧ ¬ (left A t S L G own F0 F1 U).holds db x)
    (step := gives (fun acc => A.froms t ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc))
      (fun acc => A.held ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc)))
    (fun acc new ha hn x hx => by
      obtain ⟨⟨g, hg, _, rfl⟩, c⟩ := (h.mem_gives hn).mp hx
      exact ⟨h.fires_now (fun x hx => (ha x hx).1) hg, fun k => c (.inl k)⟩) (U.length + 1)
    ((A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1).filter fun f => !decide (f ∈ A.held (left A t S L G own F0 F1 U)
        (A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1))) _ (fun x hx => by
      obtain ⟨a, b⟩ := List.mem_filter.mp hx
      refine ⟨h.new_all x a, fun k => ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, h.held] at b
      exact b ⟨a, k⟩) fun _ k => k
  exact fun x hx => (all x hx).2

/-- What stands again at once is held or given. -/
theorem stands_given {x : Fact} (hx : x ∈ A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1) : (left A t S L G own F0 F1 U).holds db x ∨ x ∈ W A t S L G own F0 F1 U := by
  by_cases k : (left A t S L G own F0 F1 U).holds db x
  · exact .inl k
  · refine .inr (rounds_sub _ _ _ x (List.mem_filter.mpr ⟨hx, ?_⟩))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, h.held]
    exact fun c => k c.2

theorem left_in : ∀ x ∈ (left A t S L G own F0 F1 U).2, x ∈ U := by
  intro x hx
  have hx : x ∈ gainedOf (gainedOf S.2 L G) _ [] := hx
  simp only [gainedOf, List.mem_append, List.mem_filter] at hx
  rcases hx with ⟨⟨k, _⟩ | k, _⟩ | k
  · exact h.inU.1 x k
  · exact h.inU.2.2.1 x k
  · exact absurd k List.not_mem_nil

theorem stands_in : ∀ x ∈ A.stands t (left A t S L G own F0 F1 U) L G (D A t S L G own F0 F1 U) F0 F1, x ∈ U := by
  intro x hx
  obtain ⟨_, uL, uG, _, u1⟩ := h.inU
  simp only [Family.stands, mem_ddS, List.mem_append, List.mem_filter, Family.draws, Family.doubts] at hx
  rcases hx with k | k | k | k
  · exact u1 x k.1
  · exact h.doubted_in _ x ((h.again _ x (fun y hy => (h.doubted_all _ y hy).2) (fun y hy => (h.doubted_all _ y hy).1) fun _ hy => h.left_follows hy).mp k).1
  · exact (h.reach _ G h.left_in uG).1 x k
  · exact (h.reach _ L h.left_in uL).2 x k

theorem gives_in : ∀ acc new, (∀ x ∈ acc, x ∈ U) → (∀ x ∈ new, x ∈ acc) →
    ∀ x ∈ gives (fun acc => A.froms t ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc))
      (fun acc => A.held ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc)) acc new, x ∈ U :=
  fun acc new ha hn x hx => (h.reach _ new (fun y hy => (List.mem_append.mp hy).elim (h.left_in y) (ha y)) fun y hy => ha y (hn y hy)).1 x
    (mem_ddS.mp (List.mem_filter.mp hx).1)

theorem standing_in : ∀ x ∈ W A t S L G own F0 F1 U, x ∈ U :=
  rounds_all h.gives_in _ _ _ (fun x hx => h.stands_in x (List.mem_filter.mp hx).1) fun _ k => k

/-- All that a level hands on is in U. -/
theorem settle_in : (∀ x ∈ (A.settle (U.length + 1) t S L G own F0 F1).1, x ∈ U) ∧ (∀ x ∈ (A.settle (U.length + 1) t S L G own F0 F1).2.1, x ∈ U) ∧
    ∀ x ∈ (A.settle (U.length + 1) t S L G own F0 F1).2.2, x ∈ U := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  rotate_left 2
  · have hx : x ∈ (D A t S L G own F0 F1 U).filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
        (W A t S L G own F0 F1 U).filter fun f => !decide (f ∈ D A t S L G own F0 F1 U) := hx
    exact (List.mem_append.mp hx).elim (fun k => h.doubted_in _ x (List.mem_filter.mp k).1) fun k => h.standing_in x (List.mem_filter.mp k).1
  · intro x hx
    have hx : x ∈ ddS (L.filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
        (D A t S L G own F0 F1 U).filter fun f => !decide (f ∈ W A t S L G own F0 F1 U)) := hx
    rcases List.mem_append.mp (mem_ddS.mp hx) with k | k
    · exact h.inU.2.1 x (List.mem_filter.mp k).1
    · exact h.doubted_in _ x (List.mem_filter.mp k).1
  · intro x hx
    rcases List.mem_append.mp hx with k | k
    · exact h.inU.2.2.1 x k
    · exact h.standing_in x (List.mem_filter.mp k).1

/-- And what is drawn from what a level gives is held or given too. -/
theorem standing_closed {g : Inst Fact} (hg : R g) (hb : ∀ b ∈ g.body, (left A t S L G own F0 F1 U).holds db b ∨ b ∈ W A t S L G own F0 F1 U)
    (hs : ∀ f, g.stops f → ¬ B' f) (hw : ∃ b ∈ g.body, b ∈ W A t S L G own F0 F1 U) :
    (left A t S L G own F0 F1 U).holds db g.head ∨ g.head ∈ W A t S L G own F0 F1 U := by
  have all := rounds_end (U := U)
    (step := gives (fun acc => A.froms t ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc))
      (fun acc => A.held ((left A t S L G own F0 F1 U).1, (left A t S L G own F0 F1 U).2 ++ acc)))
    h.gives_in
    (I := fun acc new => (∀ x ∈ acc, Here R own F0 F1 x) ∧ ∀ g, R g → (∀ b ∈ g.body, (left A t S L G own F0 F1 U).holds db b ∨ b ∈ acc) →
      (∀ f, g.stops f → ¬ B' f) → (∃ b ∈ g.body, b ∈ acc) → (∀ b ∈ g.body, b ∉ new) → (left A t S L G own F0 F1 U).holds db g.head ∨ g.head ∈ acc)
    (fun acc new hn hi => by
      refine ⟨fun x hx => ?_, fun g hg hb hs ⟨b, hbg, k⟩ kn => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hi.1 x hx
        · obtain ⟨⟨g, hg, _, rfl⟩, _⟩ := (h.mem_gives hn).mp (mem_fresh.mp hx).1
          exact .inr (.inr (.inr ⟨g, hg.1, rfl⟩))
      · have hb' : ∀ b ∈ g.body, (left A t S L G own F0 F1 U).holds db b ∨ b ∈ acc := fun b k => by
          rcases hb b k with c | c
          · exact .inl c
          · exact .inr ((List.mem_append.mp c).resolve_right (kn b k))
        have hacc := (List.mem_append.mp k).resolve_right (kn b hbg)
        by_cases hnew : ∃ b ∈ g.body, b ∈ new
        · have fires : FiresIn R (fun x => (left A t S L G own F0 F1 U).holds db x ∨ x ∈ acc) g := ⟨hg, hb', fun f hf c => by
            rcases c with c | c
            · exact hs f hf ((h.stop_left hg hf).mp c)
            · exact h.stop_here hg hf (hi.1 f c)⟩
          by_cases hh : (left A t S L G own F0 F1 U).holds db g.head ∨ g.head ∈ acc
          · exact hh.imp_right (List.mem_append_left _)
          · exact .inr (List.mem_append_right _ (mem_fresh.mpr ⟨(h.mem_gives hn).mpr ⟨⟨g, fires, hnew, rfl⟩, hh⟩, fun c => hh (.inr c)⟩))
        · exact (hi.2 g hg hb' hs ⟨b, hbg, hacc⟩ fun b k c => hnew ⟨b, k, c⟩).imp_right (List.mem_append_left _))
    (U.length + 1) (news A t S L G own F0 F1 U) (news A t S L G own F0 F1 U) (Nat.lt_succ_of_le (List.length_filter_le _ _)) (fun x hx => h.stands_in x (List.mem_filter.mp hx).1) (fun _ k => k)
    ⟨fun x hx => (h.new_all x (List.mem_filter.mp hx).1).2, fun g _ _ _ k kn => k.elim fun b k => absurd k.2 (kn b k.1)⟩
  exact all.2 g hg hb hs hw fun _ _ => List.not_mem_nil

/-- What is held once a level is settled. -/
theorem holds_settled {x : Fact} :
    (S.after (A.settle (U.length + 1) t S L G own F0 F1).1 (A.settle (U.length + 1) t S L G own F0 F1).2.1).holds db x ↔
      (left A t S L G own F0 F1 U).holds db x ∨ x ∈ W A t S L G own F0 F1 U := by
  rw [holds_after, h.holds_left]
  show (S.holds db x ∧ x ∉ ddS (L.filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
      (D A t S L G own F0 F1 U).filter fun f => !decide (f ∈ W A t S L G own F0 F1 U))) ∨
    x ∈ G ++ (W A t S L G own F0 F1 U).filter (fun f => !decide (f ∈ D A t S L G own F0 F1 U)) ↔ _
  simp only [mem_ddS, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨a, b⟩ | a | a)
    · by_cases k : x ∈ W A t S L G own F0 F1 U
      · exact .inr k
      · exact .inl (.inl ⟨a, fun c => b (.inl ⟨c, k⟩), fun c => b (.inr ⟨c, k⟩)⟩)
    · exact .inl (.inr a)
    · exact .inr a.1
  · rintro ((⟨a, b, c⟩ | a) | a)
    · exact .inl ⟨a, fun k => k.elim (fun k => b k.1) fun k => c k.1⟩
    · exact .inr (.inl a)
    · by_cases k : x ∈ D A t S L G own F0 F1 U
      · exact .inl ⟨(h.doubted_all _ x k).1, fun c => c.elim (fun c => c.2 a) fun c => c.2 a⟩
      · exact .inr (.inr ⟨a, k⟩)

theorem settles : Settled R B B' (fun x => x ∈ L ∨ x ∈ D A t S L G own F0 F1 U)
    (fun x => (left A t S L G own F0 F1 U).holds db x ∨ x ∈ W A t S L G own F0 F1 U) where
  kept x hx hn := .inl (h.holds_left.mpr (.inl ⟨(h.before x).mpr hx, fun k => hn (.inl k), fun k => hn (.inr k)⟩))
  base x hx := by
    rcases h.given x hx with k | k | k
    · by_cases hD : x ∈ D A t S L G own F0 F1 U
      · exact h.stands_given (h.mem_stands.mpr (.inr (.inl ⟨hD, .inl hx⟩)))
      · refine .inl (h.holds_left.mpr (.inl ⟨k, fun c => ?_, hD⟩))
        rcases (h.gone x c).2 with o | o
        · exact hD (first_doubted _ (.inl o))
        · exact o.1 hx
    · exact .inl (h.holds_left.mpr (.inr k))
    · exact h.stands_given (h.mem_stands.mpr (.inl k))
  again g hg hb hs ho := by
    by_cases hw : ∃ b ∈ g.body, b ∈ W A t S L G own F0 F1 U
    · exact h.standing_closed hg hb hs hw
    · have hD : g.head ∈ D A t S L G own F0 F1 U := by
        rcases ho with c | c
        · rcases (h.gone _ c).2 with o | o
          · exact first_doubted _ (.inl o)
          · exact absurd ⟨g, hg, rfl⟩ o.2
        · exact c
      exact h.stands_given (h.mem_stands.mpr (.inr (.inl ⟨hD, .inr ⟨g, ⟨hg, fun b k => (hb b k).resolve_right fun c => hw ⟨b, k, c⟩,
        fun f hf c => hs f hf ((h.stop_left hg hf).mp c)⟩, rfl⟩⟩)))
  gained g hg hb hs hn := by
    by_cases hw : ∃ b ∈ g.body, b ∈ W A t S L G own F0 F1 U
    · exact h.standing_closed hg hb hs hw
    · have hb' : ∀ b ∈ g.body, (left A t S L G own F0 F1 U).holds db b := fun b k => (hb b k).resolve_right fun c => hw ⟨b, k, c⟩
      refine h.stands_given (h.mem_stands.mpr (.inr (.inr ⟨g, ⟨hg, hb', fun f hf c => hs f hf ((h.stop_left hg hf).mp c)⟩, ?_, rfl⟩)))
      rcases hn with ⟨b, k, c⟩ | ⟨f, k, c⟩
      · refine .inl ⟨b, k, ?_⟩
        rcases h.holds_left.mp (hb' b k) with o | o
        · exact absurd ((h.before b).mp o.1) c
        · exact o
      · refine .inr ⟨f, ?_, k⟩
        rcases h.lost f c (hs f k) with o | o
        · exact o
        · exact absurd (.inr (.inl o.1)) (h.stop_here hg k)

/-- **Once a level is settled, the store holds the model of what is given now.** -/
theorem level_model (x : Fact) :
    (S.after (A.settle (U.length + 1) t S L G own F0 F1).1 (A.settle (U.length + 1) t S L G own F0 F1).2.1).holds db x ↔ Follows R B' x := by
  rw [h.holds_settled]
  refine exact h.settles (fun x hx => ?_) x
  rcases hx with k | k
  · exact h.left_follows k
  · exact (h.standing_all x k).1

/-- **What a level says is lost, the model before has and the one after has not**: nothing else, and all of it. -/
theorem level_lost (x : Fact) : x ∈ (A.settle (U.length + 1) t S L G own F0 F1).1 ↔ Follows R B x ∧ ¬ Follows R B' x := by
  have m := h.level_model x
  rw [holds_after] at m
  rw [← m, ← h.before x]
  constructor
  · intro k
    have e : (x ∈ L ∧ x ∉ W A t S L G own F0 F1 U) ∨ (x ∈ D A t S L G own F0 F1 U ∧ x ∉ W A t S L G own F0 F1 U) := by
      have : x ∈ ddS (L.filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
          (D A t S L G own F0 F1 U).filter fun f => !decide (f ∈ W A t S L G own F0 F1 U)) := k
      simpa [mem_ddS] using this
    have a : S.holds db x := e.elim (fun e => (h.gone x e.1).1) fun e => (h.doubted_all _ x e.1).1
    refine ⟨a, ?_⟩
    rintro (c | c)
    · exact c.2 k
    · rcases List.mem_append.mp c with c | c
      · exact (h.gained x c).2 a
      · exact e.elim (fun e => e.2 (List.mem_filter.mp c).1) fun e => e.2 (List.mem_filter.mp c).1
  · rintro ⟨a, b⟩
    exact Classical.byContradiction fun k => b (.inl ⟨a, k⟩)

/-- **What it says is gained, the model after has and the one before has not.** -/
theorem level_gained (x : Fact) : x ∈ (A.settle (U.length + 1) t S L G own F0 F1).2.1 ↔ Follows R B' x ∧ ¬ Follows R B x := by
  have m := h.level_model x
  rw [holds_after] at m
  rw [← m, ← h.before x]
  constructor
  · intro k
    refine ⟨.inr k, fun a => ?_⟩
    rcases List.mem_append.mp k with c | c
    · exact (h.gained x c).2 a
    · obtain ⟨w, d⟩ := List.mem_filter.mp c
      have d : x ∉ D A t S L G own F0 F1 U := by simpa using d
      -- held before, not in doubt and given by the level: then a lost one of its own, which is in doubt
      have out : ¬ (left A t S L G own F0 F1 U).holds db x := fun c => by
        have := h.new_fresh x w
        exact this c
      refine out (h.holds_left.mpr (.inl ⟨a, fun l => ?_, d⟩))
      rcases (h.gone x l).2 with o | o
      · exact d (first_doubted _ (.inl o))
      · rcases (h.standing_all x w).1.of with c | c
        · exact o.1 c
        · exact o.2 c
  · rintro ⟨a | a, b⟩
    · exact absurd a.1 b
    · exact a

/-- What a level hands on, each once: no more than there are facts in U. -/
theorem settle_few (hG : G.Nodup) : (A.settle (U.length + 1) t S L G own F0 F1).1.length ≤ U.length ∧
    (A.settle (U.length + 1) t S L G own F0 F1).2.1.Nodup ∧ (A.settle (U.length + 1) t S L G own F0 F1).2.2.length ≤ 2 * U.length := by
  have nD : (D A t S L G own F0 F1 U).Nodup := rounds_once _ _ _ (nodup_ddS _)
  have nW : (W A t S L G own F0 F1 U).Nodup := rounds_once _ _ _ ((nodup_ddS _).sublist List.filter_sublist)
  refine ⟨(nodup_ddS _).length_le_of_subset fun x hx => h.settle_in.1 x hx, List.nodup_append.mpr ⟨hG, nW.sublist List.filter_sublist, ?_⟩, ?_⟩
  · rintro a ha b hb rfl
    exact h.new_fresh a (List.mem_filter.mp hb).1 (h.holds_left.mpr (.inr ha))
  · have a := (nD.sublist (List.filter_sublist (p := fun f => !decide (f ∈ W A t S L G own F0 F1 U)))).length_le_of_subset (l₂ := U)
      fun x hx => h.doubted_in _ x (List.mem_filter.mp hx).1
    have b := (nW.sublist (List.filter_sublist (p := fun f => !decide (f ∈ D A t S L G own F0 F1 U)))).length_le_of_subset (l₂ := U)
      fun x hx => h.standing_in x (List.mem_filter.mp hx).1
    show ((D A t S L G own F0 F1 U).filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
      (W A t S L G own F0 F1 U).filter fun f => !decide (f ∈ D A t S L G own F0 F1 U)).length ≤ _
    rw [List.length_append]; omega

/-- And the changed ones that it hands on are those of both that the level itself concludes. -/
theorem level_changed (x : Fact) : x ∈ (A.settle (U.length + 1) t S L G own F0 F1).2.2 →
    (Follows R B x ↔ ¬ Follows R B' x) ∧ Here R own F0 F1 x := by
  intro k
  have e : x ∈ (D A t S L G own F0 F1 U).filter (fun f => !decide (f ∈ W A t S L G own F0 F1 U)) ++
      (W A t S L G own F0 F1 U).filter (fun f => !decide (f ∈ D A t S L G own F0 F1 U)) := k
  rcases List.mem_append.mp e with c | c
  · have l := (h.level_lost x).mp (mem_ddS.mpr (List.mem_append_right _ c))
    refine ⟨⟨fun _ => l.2, fun _ => l.1⟩, ?_⟩
    rcases (h.doubted_all _ x (List.mem_filter.mp c).1).2 with o | o | o
    · exact .inl o
    · exact .inr (.inl o)
    · exact .inr (.inr (.inr o))
  · have g := (h.level_gained x).mp (List.mem_append_right _ c)
    exact ⟨⟨fun a => absurd a g.2, fun b => absurd g.1 b⟩, (h.standing_all x (List.mem_filter.mp c).1).2⟩

end Level

/-! ## The levels of an app -/

/-- An app by its levels: the level whose rules or folds conclude a fact, if any do; the rules of each level under their
assignments; the bindings that a level's folds are made of, each with the group it is of; and what a level folds the
bindings of a group to, over facts. -/
structure App where
  lev : Fact → Option Nat
  rules : Nat → Inst Fact → Prop
  groups : Nat → Inst Fact → Prop
  fold : Nat → (Fact → Prop) → Fact → Fact → Prop

namespace App

/-- A level concludes facts of its own, and reads those of the levels up to it: what stands in the way of a rule and what
is folded are of the levels below. A fold is made of its group's bindings. -/
structure Stratified (P : App) : Prop where
  head : ∀ m g, P.rules m g → P.lev g.head = some m
  body : ∀ m g, P.rules m g → ∀ b ∈ g.body, ∀ n, P.lev b = some n → n ≤ m
  stop : ∀ m g, P.rules m g → ∀ f, g.stops f → ∀ n, P.lev f = some n → n < m
  bound : ∀ m g, P.groups m g → ∀ b ∈ g.body, ∀ n, P.lev b = some n → n < m
  denied : ∀ m g, P.groups m g → ∀ f, g.stops f → ∀ n, P.lev f = some n → n < m
  folds : ∀ m H t x, P.fold m H t x → P.lev x = some m
  grouped : ∀ m g x n H, P.groups m g → P.fold n H g.head x → n = m
  made : ∀ m H H' t x, (∀ g, P.groups m g → g.head = t → (FiresIn (P.groups m) H g ↔ FiresIn (P.groups m) H' g)) →
    (P.fold m H t x ↔ P.fold m H' t x)

/-- What is given to a level: what is entered of its own and what its folds have, and the facts of other levels. -/
def given (P : App) (E M : Fact → Prop) (m : Nat) (x : Fact) : Prop :=
  (P.lev x = some m ∧ (E x ∨ ∃ t, P.fold m M t x)) ∨ (P.lev x ≠ some m ∧ M x)

/-- The model of what is entered: each level holds what follows by its rules from what is given to it. -/
structure Model (P : App) (E M : Fact → Prop) : Prop where
  base : ∀ x, P.lev x = none → (M x ↔ E x)
  level : ∀ m x, P.lev x = some m → (M x ↔ Follows (P.rules m) (P.given E M m) x)

/-- Whether a level reads a fact. -/
def reads (P : App) (m : Nat) (x : Fact) : Prop := ∃ g, (P.rules m g ∨ P.groups m g) ∧ (x ∈ g.body ∨ g.stops x)

/-- The definitions of an app answer what its rules and folds say, where E is what is entered now. Stage 2m is that of the
folds of level m and 2m + 1 that of its rules. Was is the model before the change. -/
structure Says (P : App) (A : Family) (db E M Was : Fact → Prop) (U W : List Fact) : Prop where
  froms : ∀ m S N, (∀ x ∈ N, St.holds db S x) → ∀ x,
    x ∈ A.froms (m + m + 1) S N ↔ ∃ g, FiresIn (P.rules m) (S.holds db) g ∧ (∃ b ∈ g.body, b ∈ N) ∧ g.head = x
  against : ∀ m S N x, x ∈ A.against (m + m + 1) S N ↔ ∃ g, FiresIn (P.rules m) (St.holds db S) g ∧ (∃ f ∈ N, g.stops f) ∧ g.head = x
  froms' : ∀ m S N, (∀ x ∈ N, St.holds db S x) → ∀ x,
    x ∈ A.froms (m + m) S N ↔ ∃ g, FiresIn (P.groups m) (S.holds db) g ∧ (∃ b ∈ g.body, b ∈ N) ∧ g.head = x
  against' : ∀ m S N x, x ∈ A.against (m + m) S N ↔ ∃ g, FiresIn (P.groups m) (St.holds db S) g ∧ (∃ f ∈ N, g.stops f) ∧ g.head = x
  fold : ∀ S T x, x ∈ A.fold S T ↔ ∃ t ∈ T, ∃ m, P.fold m (St.holds db S) t x
  /-- What gives a fact again is asked while its level is settled: of a state that holds the model of the levels below, and
  of the level itself nothing that the model lacks, nor any of the facts asked. Those held before the change, and what is
  entered now and did not hold then is in the state. -/
  again : ∀ S N x m, P.lev x = some m → (∀ y, (∀ n, P.lev y = some n → n < m) → (St.holds db S y ↔ M y)) →
    (∀ y, P.lev y = some m → St.holds db S y → M y) → (∀ y ∈ N, ¬ St.holds db S y) → (∀ y ∈ N, Was y) →
    (∀ y, P.lev y = some m → E y → Was y ∨ St.holds db S y) → (x ∈ A.again S N ↔
    x ∈ N ∧ (E x ∨ (∃ t, P.fold m (St.holds db S) t x) ∨ ∃ g, FiresIn (P.rules m) (St.holds db S) g ∧ g.head = x))
  onlyAgain : ∀ S N, ∀ x ∈ A.again S N, x ∈ N
  held : ∀ S N x, x ∈ A.held S N ↔ x ∈ N ∧ St.holds db S x
  reach : ∀ (S : St) N, (∀ x ∈ S.2, x ∈ U) → (∀ x ∈ N, x ∈ U) → ∀ m,
    ((∀ x ∈ A.froms (m + m + 1) S N, x ∈ U) ∧ ∀ x ∈ A.against (m + m + 1) S N, x ∈ U) ∧
      (∀ x ∈ A.froms (m + m) S N, x ∈ W) ∧ ∀ x ∈ A.against (m + m) S N, x ∈ W
  folded : ∀ (S : St) T, (∀ x ∈ S.2, x ∈ U) → (∀ x ∈ T, x ∈ W) → ∀ x ∈ A.fold S T, x ∈ U

theorem follows_other {P : App} (wf : P.Stratified) {m : Nat} {B : Fact → Prop} {x : Fact} (hx : P.lev x ≠ some m) :
    Follows (P.rules m) B x ↔ B x :=
  ⟨fun h => by
    rcases h.of with h | ⟨g, hg, rfl⟩
    · exact h
    · exact absurd (wf.head m g hg) hx, .given⟩

/-- What a level concludes depends on what it reads. -/
theorem follows_read {R : Inst Fact → Prop} {B B' : Fact → Prop} {m : Nat} {lev : Fact → Option Nat}
    (same : ∀ x, lev x = some m ∨ (∃ g, R g ∧ (x ∈ g.body ∨ g.stops x)) → (B x ↔ B' x)) {x : Fact} (hx : Follows R B x) :
    (lev x = some m ∨ ∃ g, R g ∧ (x ∈ g.body ∨ g.stops x)) → Follows R B' x := by
  induction hx with
  | given h => exact fun k => .given ((same _ k).mp h)
  | gives hg _ hs ih =>
    exact fun _ => .gives hg (fun b hb => ih b hb (.inr ⟨_, hg, .inl hb⟩)) (fun f hf k => hs f hf ((same f (.inr ⟨_, hg, .inr hf⟩)).mpr k))

/-- The state of a change once the levels below k are settled: of their facts, and of those no level concludes, L holds
what the model before has and the one after has not, and G the reverse; of the others, what is entered no longer, and
what is entered now and was not held. -/
structure Settling (P : App) (E E' M M' : Fact → Prop) (k : Nat) (L G : List Fact) : Prop where
  lost : ∀ x, (∀ m, P.lev x = some m → m < k) → (x ∈ L ↔ M x ∧ ¬ M' x)
  gained : ∀ x, (∀ m, P.lev x = some m → m < k) → (x ∈ G ↔ M' x ∧ ¬ M x)
  lostYet : ∀ x m, P.lev x = some m → k ≤ m → (x ∈ L ↔ E x ∧ ¬ E' x)
  gainedYet : ∀ x m, P.lev x = some m → k ≤ m → (x ∈ G ↔ E' x ∧ ¬ M x)

section
variable {P : App} (wf : P.Stratified) {A : Family} {db E E' M M' : Fact → Prop} {U W : List Fact} (says : P.Says A db E' M' M U W)
  {S : St} (before : ∀ x, S.holds db x ↔ M x) (old : P.Model E M) (new : P.Model E' M') {k : Nat} {L G own : List Fact}
  (at' : P.Settling E E' M M' k L G) (hown : ∀ x, x ∈ own ↔ P.lev x = some k ∧ E x ∧ ¬ E' x)
  (hU : (∀ x ∈ S.2, x ∈ U) ∧ (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U)
include wf says before old new at' hown hU

omit wf says before old new hown hU in
theorem Settling.lost_held (old : P.Model E M) {x : Fact} (hx : x ∈ L) : M x := by
  by_cases h : ∀ m, P.lev x = some m → m < k
  · exact ((at'.lost x h).mp hx).1
  · obtain ⟨m, h⟩ := Classical.not_forall.mp h
    obtain ⟨hm, h⟩ := Classical.not_imp.mp h
    exact (old.level m x hm).mpr (.given (.inl ⟨hm, .inl ((at'.lostYet x m hm (Nat.le_of_not_lt h)).mp hx).1⟩))

omit wf says before old new hown hU in
theorem Settling.gained_new {x : Fact} (hx : x ∈ G) : ¬ M x := by
  by_cases h : ∀ m, P.lev x = some m → m < k
  · exact ((at'.gained x h).mp hx).2
  · obtain ⟨m, h⟩ := Classical.not_forall.mp h
    obtain ⟨hm, h⟩ := Classical.not_imp.mp h
    exact ((at'.gainedYet x m hm (Nat.le_of_not_lt h)).mp hx).2

omit wf says old new hown hU in
/-- Of the levels settled, the state after the change holds the model after. -/
theorem Settling.holds {x : Fact} (h : ∀ m, P.lev x = some m → m < k) : (S.after L G).holds db x ↔ M' x := by
  rw [holds_after, before, at'.lost x h, at'.gained x h]
  by_cases a : M x <;> by_cases b : M' x <;> simp [a, b]

omit says before old new at' hown hU in
/-- The bindings of a level's folds are of the levels below. -/
theorem groups_same {H H' : Fact → Prop} {m : Nat} (h : ∀ x, (∀ n, P.lev x = some n → n < m) → (H x ↔ H' x)) (x : Fact) :
    (∃ t, P.fold m H t x) ↔ ∃ t, P.fold m H' t x := by
  refine exists_congr fun t => wf.made m H H' t x fun g hg _ => ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, fun y hy => (h y (wf.bound m g hg y hy)).mp (b y hy), fun f hf k => c f hf ((h f (wf.denied m g hg f hf)).mpr k)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, fun y hy => (h y (wf.bound m g hg y hy)).mpr (b y hy), fun f hf k => c f hf ((h f (wf.denied m g hg f hf)).mp k)⟩

omit new hown hU in
/-- The groups that a change touches are those whose bindings it changes. -/
theorem touched {t x : Fact} (hx : ¬ t ∈ ddS (A.doubts (k + k) S L G ++ A.draws (k + k) (S.after L G) L G)) :
    P.fold k (S.holds db) t x ↔ P.fold k ((S.after L G).holds db) t x := by
  simp only [mem_ddS, List.mem_append, Family.draws, Family.doubts, not_or] at hx
  obtain ⟨⟨a, b⟩, c, d⟩ := hx
  rw [says.froms' k S L (fun y hy => (before y).mpr (at'.lost_held old hy))] at a
  rw [says.against'] at b d
  rw [says.froms' k _ G (fun y hy => holds_after.mpr (.inr hy))] at c
  refine wf.made k _ _ t x fun g hg e => ⟨fun f => ?_, fun f => ?_⟩
  · refine ⟨f.1, fun y hy => holds_after.mpr (.inl ⟨f.2.1 y hy, fun l => a ⟨g, f, ⟨y, hy, l⟩, e⟩⟩), fun z hz w => ?_⟩
    rcases holds_after.mp w with w | w
    · exact f.2.2 z hz w.1
    · exact b ⟨g, f, ⟨z, w, hz⟩, e⟩
  · refine ⟨f.1, fun y hy => ?_, fun z hz w => ?_⟩
    · rcases holds_after.mp (f.2.1 y hy) with w | w
      · exact w.1
      · exact absurd ⟨g, f, ⟨y, hy, w⟩, e⟩ c
    · by_cases l : z ∈ L
      · exact d ⟨g, f, ⟨z, l, hz⟩, e⟩
      · exact f.2.2 z hz (holds_after.mpr (.inl ⟨w, l⟩))


/-- The groups of a level's folds that a change touches. -/
abbrev T (A : Family) (S : St) (k : Nat) (L G : List Fact) : List Fact := ddS (A.doubts (k + k) S L G ++ A.draws (k + k) (S.after L G) L G)

omit wf new hown hU in
theorem touched_group {y : Fact} (hy : y ∈ T A S k L G) : ∃ g, P.groups k g ∧ g.head = y := by
  simp only [mem_ddS, List.mem_append, Family.draws, Family.doubts] at hy
  rw [says.froms' k S L (fun y hy => (before y).mpr (at'.lost_held old hy)), says.against', says.against',
    says.froms' k _ G (fun y hy => holds_after.mpr (.inr hy))] at hy
  rcases hy with (⟨g, f, _, e⟩ | ⟨g, f, _, e⟩) | ⟨g, f, _, e⟩ | ⟨g, f, _, e⟩ <;> exact ⟨g, f.1, e⟩

/-- What is given to a level now, by the state once the levels below it are settled. -/
abbrev now (P : App) (db E' : Fact → Prop) (S : St) (k : Nat) (L G : List Fact) : Fact → Prop :=
  fun x => (P.lev x = some k ∧ (E' x ∨ ∃ t, P.fold k ((S.after L G).holds db) t x)) ∨ (P.lev x ≠ some k ∧ (S.after L G).holds db x)

omit wf says before old new at' hown hU in
theorem given_same {H H' : Fact → Prop} (h : ∀ x, H x ↔ H' x) : H = H' := funext fun x => propext (h x)

omit says old hown hU in
/-- What a level gives now is what the model after has of it. -/
theorem follows_now {x : Fact} (hx : P.lev x = some k) : Follows (P.rules k) (now P db E' S k L G) x ↔ M' x := by
  rw [new.level k x hx]
  have cur : ∀ y, (∀ n, P.lev y = some n → n < k) → ((S.after L G).holds db y ↔ M' y) := fun y hy => at'.holds before hy
  have same : ∀ y, P.lev y = some k ∨ (∃ g, P.rules k g ∧ (y ∈ g.body ∨ g.stops y)) → (now P db E' S k L G y ↔ P.given E' M' k y) := by
    intro y hy
    by_cases l : P.lev y = some k
    · simp only [now, given, l, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact or_congr Iff.rfl (groups_same wf cur y)
    · simp only [now, given, l, false_and, ne_eq, not_false_eq_true, true_and, false_or]
      refine cur y fun n hn => ?_
      rcases hy with hy | ⟨g, hg, hy | hy⟩
      · exact absurd hy l
      · exact Nat.lt_of_le_of_ne (wf.body k g hg y hy n hn) fun e => l (e ▸ hn)
      · exact wf.stop k g hg y hy n hn
  exact ⟨fun c => follows_read same c (.inl hx), fun c => follows_read (fun y hy => (same y hy).symm) c (.inl hx)⟩

/-- **Each level starts as a level has to**, once those below it are settled. -/
theorem level_at : Level A db (k + k + 1) (P.rules k) (P.given E M k) (now P db E' S k L G) S L G own
    (A.fold S (T A S k L G)) (A.fold (S.after L G) (T A S k L G)) U := by
  have sm : St.holds db S = M := given_same before
  have foldM : ∀ {m t x}, P.fold m M t x → M x := fun {m t x} f => (old.level m x (wf.folds m M t x f)).mpr (.given (.inl ⟨wf.folds m M t x f, .inr ⟨t, f⟩⟩))
  have ofFold : ∀ {S' x}, x ∈ A.fold S' (T A S k L G) → P.lev x = some k ∧ ∃ t, P.fold k (St.holds db S') t x := by
    intro S' x hx
    obtain ⟨t, a, m, c⟩ := (says.fold S' _ x).mp hx
    obtain ⟨g, hg, rfl⟩ := touched_group says before old at' a
    cases wf.grouped k g x m _ hg c
    exact ⟨wf.folds _ _ _ _ c, _, c⟩
  have toFold : ∀ {S' t x}, t ∈ T A S k L G → P.fold k (St.holds db S') t x → x ∈ A.fold S' (T A S k L G) := fun a b =>
    (says.fold _ _ _).mpr ⟨_, a, k, b⟩
  have tch := fun t x => touched wf says before old at' (t := t) (x := x)
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx hn => ?_, fun x hx => ⟨?_, fun c => at'.gained_new hx ((before x).mp c)⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ⟨(before x).mpr (at'.lost_held old hx), ?_⟩, fun x hx => ?_, fun g hg f hf => ?_, says.froms k, says.against k, fun D x hD was fol => ?_, says.held,
    fun S' N a b => (says.reach S' N a b _).1, ?_⟩
  · -- before
    rw [before]
    by_cases hx : P.lev x = some k
    · exact old.level k x hx
    · rw [follows_other wf hx]; simp [given, hx]
  · -- given
    rcases hx with ⟨l, e | f⟩ | ⟨_, c⟩
    · by_cases m : M x
      · exact .inl ((before x).mpr m)
      · exact .inr (.inl ((at'.gainedYet x k l (Nat.le_refl _)).mpr ⟨e, m⟩))
    · obtain ⟨y, f⟩ := f
      by_cases t : y ∈ T A S k L G
      · by_cases f0 : x ∈ A.fold S (T A S k L G)
        · obtain ⟨_, z, f0⟩ := ofFold f0
          exact .inl ((before x).mpr (foldM (sm ▸ f0)))
        · exact .inr (.inr ⟨toFold t f, f0⟩)
      · exact .inl ((before x).mpr (foldM (sm ▸ (tch y x t).mpr f)))
    · rcases holds_after.mp c with c | c
      · exact .inl c.1
      · exact .inr (.inl c)
  · -- lost
    rcases hx with ⟨l, e | f⟩ | ⟨l, m⟩
    · exact .inl ((at'.lostYet x k l (Nat.le_refl _)).mpr ⟨e, fun c => hn (.inl ⟨l, .inl c⟩)⟩)
    · obtain ⟨y, f⟩ := f
      by_cases t : y ∈ T A S k L G
      · exact .inr ⟨toFold t (sm.symm ▸ f), fun c => hn (.inl ⟨l, .inr (ofFold c).2⟩)⟩
      · exact absurd (.inl ⟨l, .inr ⟨y, (tch y x t).mp (sm.symm ▸ f)⟩⟩) hn
    · exact .inl (Classical.byContradiction fun c => hn (.inr ⟨l, holds_after.mpr (.inl ⟨(before x).mpr m, c⟩)⟩))
  · -- gained
    by_cases l : P.lev x = some k
    · exact .inl ⟨l, .inl ((at'.gainedYet x k l (Nat.le_refl _)).mp hx).1⟩
    · exact .inr ⟨l, holds_after.mpr (.inr hx)⟩
  · exact .inl ⟨(ofFold hx).1, .inr (ofFold hx).2⟩
  · obtain ⟨_, y, f⟩ := ofFold hx
    exact (before x).mpr (foldM (sm ▸ f))
  · -- gone
    by_cases l : P.lev x = some k
    · exact .inl ((hown x).mpr ⟨l, (at'.lostYet x k l (Nat.le_refl _)).mp hx⟩)
    · refine .inr ⟨?_, fun ⟨g, hg, e⟩ => l (e ▸ wf.head k g hg)⟩
      rintro (c | c)
      · exact l c.1
      · rcases holds_after.mp c.2 with c | c
        · exact c.2 hx
        · exact at'.gained_new c (at'.lost_held old hx)
  · obtain ⟨l, e⟩ := (hown x).mp hx
    exact (at'.lostYet x k l (Nat.le_refl _)).mpr e
  · -- below
    have no : P.lev f ≠ some k := fun c => Nat.lt_irrefl _ (wf.stop k g hg f hf k c)
    exact ⟨fun c => no ((hown f).mp c).1, fun c => no (ofFold c).1, fun c => no (ofFold c).1, fun g' hg' e => no (e ▸ wf.head k g' hg')⟩
  · -- again
    have levD : ∀ y ∈ D, P.lev y = some k := fun y hy => by
      rcases hD y hy with c | c | ⟨g, hg, e⟩
      · exact ((hown y).mp c).1
      · exact (ofFold c).1
      · exact e ▸ wf.head k g hg
    by_cases hx : x ∈ D
    · have l := levD x hx
      rw [says.again _ D x k l (fun y hy => by
          rw [holds_after]
          have : y ∉ D := fun c => Nat.lt_irrefl _ (hy k (levD y c))
          simpa [this] using at'.holds before hy)
        (fun y hy c => (follows_now wf before new at' hy).mp (fol y c)) (fun y hy c => by
          rw [holds_after] at c
          exact c.elim (fun c => c.2 hy) List.not_mem_nil) (fun y hy => (before y).mp (was y hy)) fun y hy e => by
          by_cases m : M y
          · exact .inl m
          · have g := (at'.gainedYet y k hy (Nat.le_refl _)).mpr ⟨e, m⟩
            exact .inr (holds_after.mpr (.inl ⟨holds_after.mpr (.inr g), fun c => m ((before y).mp (was y c))⟩))]
      refine and_congr_right fun _ => ?_
      rw [groups_same wf (H' := (S.after L G).holds db) (fun y hy => ?_), ← or_assoc]
      · refine or_congr ⟨fun c => .inl ⟨l, c⟩, fun c => c.elim (·.2) fun c => absurd l c.1⟩ Iff.rfl
      · rw [holds_after]
        have : y ∉ D := fun c => Nat.lt_irrefl _ (hy k (levD y c))
        simp [this]
    · exact ⟨fun c => absurd (says.onlyAgain _ _ x c) hx, fun c => absurd c.1 hx⟩
  · have after : ∀ x ∈ (S.after L G).2, x ∈ U := fun x hx =>
      (List.mem_append.mp hx).elim (fun hx => hU.1 x (List.mem_filter.mp hx).1) (hU.2.2 x)
    have inT : ∀ x ∈ T A S k L G, x ∈ W := fun x hx => by
      simp only [mem_ddS, List.mem_append, Family.draws, Family.doubts] at hx
      rcases hx with (hx | hx) | hx | hx
      · exact (says.reach S L hU.1 hU.2.1 _).2.1 x hx
      · exact (says.reach S G hU.1 hU.2.2 _).2.2 x hx
      · exact (says.reach _ G after hU.2.2 _).2.1 x hx
      · exact (says.reach _ L after hU.2.1 _).2.2 x hx
    exact ⟨hU.1, hU.2.1, hU.2.2, says.folded _ _ hU.1 inT, says.folded _ _ after inT⟩

/-- What a level settles, with its folds: the lost and the gained. -/
abbrev outcome (A : Family) (S : St) (k : Nat) (L G own U : List Fact) : List Fact × List Fact × List Fact :=
  A.settle (U.length + 1) (k + k + 1) S L G own (A.fold S (T A S k L G)) (A.fold (S.after L G) (T A S k L G))

/-- Of other levels' facts, a level changes none. -/
theorem outcome_other {x : Fact} (hx : P.lev x ≠ some k) :
    (x ∈ (outcome A S k L G own U).1 ↔ x ∈ L) ∧ (x ∈ (outcome A S k L G own U).2.1 ↔ x ∈ G) := by
  have h := level_at wf says before old new at' hown hU
  have l := h.level_lost x
  have g := h.level_gained x
  have n : now P db E' S k L G x ↔ (M x ∧ x ∉ L) ∨ x ∈ G := by simp [now, hx, holds_after, before]
  rw [follows_other wf hx, follows_other wf hx, n, show P.given E M k x ↔ M x by simp [given, hx]] at l g
  have a : x ∈ L → M x := at'.lost_held old
  have b : x ∈ G → ¬ M x := at'.gained_new
  refine ⟨l.trans ?_, g.trans ?_⟩
  · by_cases c1 : x ∈ L <;> by_cases c2 : x ∈ G <;> by_cases c3 : M x <;> simp_all
  · by_cases c1 : x ∈ L <;> by_cases c2 : x ∈ G <;> by_cases c3 : M x <;> simp_all

/-- **A level settled, the next can be.** -/
theorem settled_next : P.Settling E E' M M' (k + 1) (outcome A S k L G own U).1 (outcome A S k L G own U).2.1 := by
  have h := level_at wf says before old new at' hown hU
  have other := fun x => outcome_other wf says before old new at' hown hU (x := x)
  have mine : ∀ x, P.lev x = some k → (x ∈ (outcome A S k L G own U).1 ↔ M x ∧ ¬ M' x) ∧ (x ∈ (outcome A S k L G own U).2.1 ↔ M' x ∧ ¬ M x) := by
    intro x hx
    have l := h.level_lost x
    have g := h.level_gained x
    rw [follows_now wf before new at' hx, ← old.level k x hx] at l g
    exact ⟨l, g⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x m hm hk => ?_, fun x m hm hk => ?_⟩
  · by_cases l : P.lev x = some k
    · exact (mine x l).1
    · exact (other x l).1.trans (at'.lost x fun m hm => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hx m hm)) fun e => l (e ▸ hm))
  · by_cases l : P.lev x = some k
    · exact (mine x l).2
    · exact (other x l).2.trans (at'.gained x fun m hm => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hx m hm)) fun e => l (e ▸ hm))
  · exact (other x (by rw [hm]; simp; omega)).1.trans (at'.lostYet x m hm (by omega))
  · exact (other x (by rw [hm]; simp; omega)).2.trans (at'.gainedYet x m hm (by omega))


omit wf new hown hU in
/-- **A level that reads no changed fact, and of whose own nothing entered is lost, has nothing to settle.** -/
theorem quiet_outcome (none : ∀ x ∈ own, False) (quiet : ∀ x, x ∈ L ∨ x ∈ G → ¬ P.reads k x) :
    (∀ x, x ∈ (outcome A S k L G own U).1 ↔ x ∈ L) ∧ (∀ x, x ∈ (outcome A S k L G own U).2.1 ↔ x ∈ G) := by
  have empty : ∀ {l : List Fact}, (∀ x, x ∉ l) → l = [] := fun h => List.eq_nil_iff_forall_not_mem.mpr h
  have hL : ∀ y ∈ L, S.holds db y := fun y hy => (before y).mpr (at'.lost_held old hy)
  have hT : T A S k L G = [] := empty fun x hx => by
    simp only [mem_ddS, List.mem_append, Family.draws, Family.doubts] at hx
    rw [says.froms' k S L hL, says.against', says.against', says.froms' k _ G (fun y hy => holds_after.mpr (.inr hy))] at hx
    rcases hx with (⟨g, f, ⟨b, c, d⟩, _⟩ | ⟨g, f, ⟨b, c, d⟩, _⟩) | ⟨g, f, ⟨b, c, d⟩, _⟩ | ⟨g, f, ⟨b, c, d⟩, _⟩
    · exact quiet b (.inl d) ⟨g, .inr f.1, .inl c⟩
    · exact quiet b (.inr c) ⟨g, .inr f.1, .inr d⟩
    · exact quiet b (.inr d) ⟨g, .inr f.1, .inl c⟩
    · exact quiet b (.inl c) ⟨g, .inr f.1, .inr d⟩
  have hF : ∀ S', A.fold S' (T A S k L G) = [] := fun S' => empty fun x hx => by
    obtain ⟨t, a, _⟩ := (says.fold S' _ x).mp hx
    rw [hT] at a
    exact absurd a List.not_mem_nil
  have ho : own = [] := empty fun x hx => none x hx
  have f1 : A.froms (k + k + 1) S L = [] := empty fun x hx => by
    obtain ⟨g, f, ⟨b, c, d⟩, _⟩ := (says.froms k S L hL x).mp hx
    exact quiet b (.inl d) ⟨g, .inl f.1, .inl c⟩
  have f2 : ∀ S' N, (∀ x ∈ N, x ∈ L ∨ x ∈ G) → A.against (k + k + 1) S' N = [] := fun S' N hN => empty fun x hx => by
    obtain ⟨g, f, ⟨b, c, d⟩, _⟩ := (says.against k S' N x).mp hx
    exact quiet b (hN b c) ⟨g, .inl f.1, .inr d⟩
  have f3 : ∀ S' : St, (∀ x ∈ G, S'.holds db x) → A.froms (k + k + 1) S' G = [] := fun S' hS => empty fun x hx => by
    obtain ⟨g, f, ⟨b, c, d⟩, _⟩ := (says.froms k S' G hS x).mp hx
    exact quiet b (.inr d) ⟨g, .inl f.1, .inl c⟩
  have hD : A.doubted (U.length + 1) (k + k + 1) S L G own (A.fold S (T A S k L G)) (A.fold (S.after L G) (T A S k L G)) = [] := by
    simp [Family.doubted, Family.doubts, hF, ho, f1, f2 S G fun _ h => .inr h, rounds, ddS]
  have hW : A.standing (U.length + 1) (k + k + 1) ((S.after L G).after [] []) L G [] (A.fold S (T A S k L G)) (A.fold (S.after L G) (T A S k L G)) = [] := by
    have a1 : A.again ((S.after L G).after [] []) [] = [] := empty fun x hx => absurd (says.onlyAgain _ _ x hx) List.not_mem_nil
    have a2 := f3 ((S.after L G).after [] []) fun x hx => holds_after.mpr (.inl ⟨holds_after.mpr (.inr hx), List.not_mem_nil⟩)
    simp [Family.standing, Family.stands, Family.draws, Family.doubts, hF, a1, a2, f2 _ L fun _ h => .inl h, rounds, ddS]
  constructor
  · intro x
    simp [outcome, Family.settle, hD, hW, mem_ddS]
  · intro x
    simp [outcome, Family.settle, hD, hW]

end

/-- Where the sets are the same, so is what they say of the change. -/
theorem Settling.congr {P : App} {E E' M M' : Fact → Prop} {k : Nat} {L G L' G' : List Fact} (h : P.Settling E E' M M' k L G)
    (hL : ∀ x, x ∈ L' ↔ x ∈ L) (hG : ∀ x, x ∈ G' ↔ x ∈ G) : P.Settling E E' M M' k L' G' :=
  ⟨fun x hx => (hL x).trans (h.lost x hx), fun x hx => (hG x).trans (h.gained x hx), fun x m a b => (hL x).trans (h.lostYet x m a b),
    fun x m a b => (hG x).trans (h.gainedYet x m a b)⟩

/-! ## The levels that a change wakes, in order -/

/-- The levels at which a family's facts are read, as its definitions say. -/
abbrev Wakes := List Fact → List Nat

/-- The lowest of the levels settled, and those that what it changes wakes, above it. `own` are the facts entered no
longer that rules conclude too, each with its level. -/
def next (A : Family) (wakes : Wakes) (n : Nat) (S : St) (L G : List Fact) (todo : List Nat) (own : List (Nat × Fact)) (k : Nat) :
    List Fact × List Fact × List Nat :=
  let out := A.level n (k + k) (k + k + 1) S L G ((own.filter (·.1 == k)).map (·.2))
  (out.1, out.2.1, (ddS (todo ++ wakes out.2.2)).filter (k < ·))

/-- All of them: what is lost and gained by a change, from what it enters. -/
def follow (A : Family) (wakes : Wakes) (n : Nat) (S : St) (own : List (Nat × Fact)) : Nat → List Fact → List Fact → List Nat → List Fact × List Fact
  | 0, L, G, _ => (L, G)
  | fuel + 1, L, G, todo => match todo with
    | [] => (L, G)
    | t :: ts =>
      let out := next A wakes n S L G todo own (ts.foldl min t)
      follow A wakes n S own fuel out.1 out.2.1 out.2.2

theorem foldl_min_mem : ∀ (ts : List Nat) (t : Nat), ts.foldl min t ∈ t :: ts ∧ ∀ x ∈ t :: ts, ts.foldl min t ≤ x
  | [], t => ⟨List.mem_cons_self, fun x hx => by rw [List.mem_singleton.mp hx]; exact Nat.le_refl _⟩
  | y :: ys, t => by
    obtain ⟨a, b⟩ := foldl_min_mem ys (min t y)
    rw [List.foldl_cons]
    refine ⟨?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp a with a | a
      · rw [a]
        rcases Nat.le_total t y with h | h
        · rw [Nat.min_eq_left h]; exact List.mem_cons_self
        · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)
    · have m := b (min t y) List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans m (Nat.min_le_left _ _)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_trans m (Nat.min_le_right _ _)
        · exact b x (List.mem_cons_of_mem _ hx)

section
variable {P : App} (wf : P.Stratified) {A : Family} {db E E' M M' : Fact → Prop} {U W : List Fact} (says : P.Says A db E' M' M U W)
  {S : St} (before : ∀ x, S.holds db x ↔ M x) (old : P.Model E M) (new : P.Model E' M') {own : List (Nat × Fact)}
  (hown : ∀ m x, (m, x) ∈ own ↔ P.lev x = some m ∧ E x ∧ ¬ E' x) (hS : ∀ x ∈ S.2, x ∈ U) {wakes : Wakes}
  (hwakes : ∀ N m, (∃ x ∈ N, P.reads m x) → m ∈ wakes N)
include wf says before old new hown hS

/-- The levels still to be settled: each from k on that reads a changed fact or has one of its own entered no longer. -/
def Awake (P : App) (own : List (Nat × Fact)) (k : Nat) (L G : List Fact) (todo : List Nat) : Prop :=
  ∀ m, k ≤ m → ((∃ x, (x ∈ L ∨ x ∈ G) ∧ P.reads m x) ∨ ∃ x, (m, x) ∈ own) → m ∈ todo

/-- The levels not woken are settled as they are. -/
theorem skipped {L G : List Fact} {todo : List Nat} (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U) : ∀ (d k : Nat), P.Settling E E' M M' k L G → Awake P own k L G todo →
    (∀ m ∈ todo, k + d ≤ m) → P.Settling E E' M M' (k + d) L G
  | 0, _, h, _, _ => h
  | d + 1, k, h, aw, hd => by
    have no : k ∉ todo := fun c => by have := hd k c; omega
    have none : ∀ x ∈ ([] : List Fact), False := fun _ h => absurd h List.not_mem_nil
    have quiet : ∀ x, x ∈ L ∨ x ∈ G → ¬ P.reads k x := fun x hx r => no (aw k (Nat.le_refl _) (.inl ⟨x, hx, r⟩))
    have own0 : ∀ x, x ∈ ([] : List Fact) ↔ P.lev x = some k ∧ E x ∧ ¬ E' x := fun x =>
      ⟨fun h => absurd h List.not_mem_nil, fun h => absurd (aw k (Nat.le_refl _) (.inr ⟨x, (hown k x).mpr h⟩)) no⟩
    have step := settled_next wf says before old new h own0 ⟨hS, hU⟩
    have same := quiet_outcome (U := U) says before old h none quiet
    have := skipped hU d (k + 1) (step.congr (fun x => (same.1 x).symm) fun x => (same.2 x).symm) (fun m hm => aw m (by omega)) (fun m hm => by have := hd m hm; omega)
    rwa [Nat.add_right_comm] at this

/-- A stage of the loop: the levels below k are settled, and those that the change wakes from there on are to be. -/
structure Stage (P : App) (E E' M M' : Fact → Prop) (own : List (Nat × Fact)) (U : List Fact) (top k : Nat) (L G : List Fact) (todo : List Nat) : Prop where
  settling : P.Settling E E' M M' k L G
  awake : Awake P own k L G todo
  inU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U
  once : G.Nodup
  between : ∀ m ∈ todo, k ≤ m ∧ m < top

/-- With nothing left to settle, what is lost and gained is the difference of the two models. -/
theorem Stage.done {top k : Nat} {L G : List Fact} (h : Stage P E E' M M' own U top k L G []) (bound : ∀ x m, P.lev x = some m → m < top) :
    (∀ x, x ∈ L ↔ M x ∧ ¬ M' x) ∧ ∀ x, x ∈ G ↔ M' x ∧ ¬ M x := by
  have := skipped wf says before old new hown hS h.inU top k h.settling h.awake (fun m hm => absurd hm List.not_mem_nil)
  exact ⟨fun x => this.lost x fun m hm => by have := bound x m hm; omega, fun x => this.gained x fun m hm => by have := bound x m hm; omega⟩

/-- The lowest level to be settled starts as a level has to. -/
theorem Stage.level {top k : Nat} {L G : List Fact} {t : Nat} {ts : List Nat} (h : Stage P E E' M M' own U top k L G (t :: ts)) :
    P.Settling E E' M M' (ts.foldl min t) L G ∧
      (∀ x, x ∈ (own.filter (·.1 == ts.foldl min t)).map (·.2) ↔ P.lev x = some (ts.foldl min t) ∧ E x ∧ ¬ E' x) ∧
      Level A db (ts.foldl min t + ts.foldl min t + 1) (P.rules (ts.foldl min t)) (P.given E M (ts.foldl min t)) (now P db E' S (ts.foldl min t) L G) S L G
        ((own.filter (·.1 == ts.foldl min t)).map (·.2)) (A.fold S (T A S (ts.foldl min t) L G)) (A.fold (S.after L G) (T A S (ts.foldl min t) L G)) U := by
  obtain ⟨m1, m2⟩ := foldl_min_mem ts t
  generalize ts.foldl min t = m at m1 m2 ⊢
  have km := h.between m m1
  have here := skipped wf says before old new hown hS h.inU (m - k) k h.settling h.awake (fun n hn => by have := m2 n hn; omega)
  rw [Nat.add_sub_cancel' km.1] at here
  have ownm : ∀ x, x ∈ (own.filter (·.1 == m)).map (·.2) ↔ P.lev x = some m ∧ E x ∧ ¬ E' x := fun x => by
    rw [← hown m x, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, c, rfl⟩
      obtain ⟨c, d⟩ := List.mem_filter.mp c
      exact (by simpa using d : a = m) ▸ c
    · exact fun c => ⟨(m, x), List.mem_filter.mpr ⟨c, by simp⟩, rfl⟩
  exact ⟨here, ownm, level_at wf says before old new here ownm ⟨hS, h.inU⟩⟩

include hwakes in
/-- And once it is, the loop is at the next stage. -/
theorem Stage.step {top k : Nat} (hw : ∀ N, ∀ m ∈ wakes N, m < top) {L G : List Fact} {t : Nat} {ts : List Nat}
    (h : Stage P E E' M M' own U top k L G (t :: ts)) :
    Stage P E E' M M' own U top (ts.foldl min t + 1) (next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).1
      (next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.1 (next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.2 := by
  obtain ⟨here, ownm, lev⟩ := h.level wf says before old new hown hS
  have km := (foldl_min_mem ts t).1
  generalize ts.foldl min t = m at *
  have km := h.between m km
  refine ⟨settled_next wf says before old new here ownm ⟨hS, h.inU⟩, ?_, ⟨lev.settle_in.1, lev.settle_in.2.1⟩, (lev.settle_few h.once).2.1, ?_⟩
  · -- what is changed wakes its readers
    intro n hn c
    refine List.mem_filter.mpr ⟨mem_ddS.mpr ?_, decide_eq_true (Nat.lt_of_succ_le hn)⟩
    rcases c with ⟨x, hx, r⟩ | c
    · have from' : x ∈ L ∨ x ∈ G ∨ x ∈ (outcome A S m L G ((own.filter (·.1 == m)).map (·.2)) U).2.2 := by
        rcases hx with hx | hx
        · have hx : x ∈ ddS (_ ++ _) := hx
          rcases List.mem_append.mp (mem_ddS.mp hx) with hx | hx
          · exact .inl (List.mem_filter.mp hx).1
          · exact .inr (.inr (List.mem_append_left _ hx))
        · rcases List.mem_append.mp hx with hx | hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (List.mem_append_right _ hx))
      rcases from' with a | a | a
      · exact List.mem_append_left _ (h.awake n (by omega) (.inl ⟨x, .inl a, r⟩))
      · exact List.mem_append_left _ (h.awake n (by omega) (.inl ⟨x, .inr a, r⟩))
      · exact List.mem_append_right _ (hwakes _ n ⟨x, a, r⟩)
    · exact List.mem_append_left _ (h.awake n (by omega) (.inr c))
  · intro n hn
    obtain ⟨a, b⟩ := List.mem_filter.mp hn
    refine ⟨Nat.succ_le_of_lt (of_decide_eq_true b), ?_⟩
    rcases List.mem_append.mp (mem_ddS.mp a) with a | a
    · exact (h.between n a).2
    · exact hw _ n a

include hwakes in
/-- **What a change is followed to is the difference of the two models**, where there are at most `fuel` levels left. -/
theorem follow_exact {top : Nat} (bound : ∀ x m, P.lev x = some m → m < top) (hw : ∀ N, ∀ m ∈ wakes N, m < top) :
    ∀ (fuel k : Nat) (L G : List Fact) (todo : List Nat), Stage P E E' M M' own U top k L G todo → top ≤ k + fuel →
      (∀ x, x ∈ (follow A wakes (U.length + 1) S own fuel L G todo).1 ↔ M x ∧ ¬ M' x) ∧
        ∀ x, x ∈ (follow A wakes (U.length + 1) S own fuel L G todo).2 ↔ M' x ∧ ¬ M x
  | 0, k, L, G, todo, h, hk => by
    obtain rfl : todo = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => by have := h.between m hm; omega
    exact h.done wf says before old new hown hS bound
  | fuel + 1, k, L, G, [], h, _ => h.done wf says before old new hown hS bound
  | fuel + 1, k, L, G, t :: ts, h, hk => by
    have := (h.between _ (foldl_min_mem ts t).1).1
    exact follow_exact bound hw fuel (ts.foldl min t + 1) _ _ _ (h.step wf says before old new hown hS hwakes hw) (by omega)

include hwakes in
/-- And each fact gained is found once. -/
theorem follow_once {top : Nat} (hw : ∀ N, ∀ m ∈ wakes N, m < top) :
    ∀ (fuel k : Nat) (L G : List Fact) (todo : List Nat), Stage P E E' M M' own U top k L G todo → top ≤ k + fuel →
      (follow A wakes (U.length + 1) S own fuel L G todo).2.Nodup
  | 0, _, _, _, _, h, _ => h.once
  | _ + 1, _, _, _, [], h, _ => h.once
  | fuel + 1, k, L, G, t :: ts, h, hk => by
    have := (h.between _ (foldl_min_mem ts t).1).1
    exact follow_once hw fuel (ts.foldl min t + 1) _ _ _ (h.step wf says before old new hown hS hwakes hw) (by omega)

end
end App
end Core.Change
