import LambdaHost.Core.ChangeStands

/-! # What the definitions of a compiled app say of a change -/
namespace Core.Change
open Mu Algebra JoinForm Agg Reach

/-! ## The constants -/

theorem lits_get (k : String) : ∀ C : List Fact,
    (C.foldr (fun f (m : Std.HashMap String (List Fact)) => m.insert f.1 (f :: m.getD f.1 [])) {})[k]? =
      if C.any (·.1 == k) then some (C.filter (·.1 == k)) else none
  | [] => by simp
  | f :: C => by
    rw [List.foldr_cons, Std.HashMap.getElem?_insert]
    by_cases e : f.1 = k
    · subst e
      simp only [beq_self_eq_true, ↓reduceIte, List.any_cons, Bool.true_or, List.filter_cons]
      rw [Std.HashMap.getD_eq_getD_getElem?, lits_get f.1 C]
      split
      · rfl
      · rename_i h
        have : C.filter (·.1 == f.1) = [] := List.filter_eq_nil_iff.mpr fun x hx k => h (List.any_eq_true.mpr ⟨x, hx, k⟩)
        rw [this]; rfl
    · simp only [↓reduceIte, List.any_cons, beq_eq_false_iff_ne.mpr e, Bool.false_or, List.filter_cons, Bool.false_eq_true]
      exact lits_get k C

theorem setting_lits (D : Source) (k : String) : D.setting.lits[k]? = if D.lit k then some (D.S.lits.filter (·.1 == k)) else none :=
  lits_get k D.S.lits

theorem lit_contains (D : Source) : D.setting.lits.contains = D.lit := by
  funext k
  rw [← Std.HashMap.isSome_getElem?_eq_contains, setting_lits]
  cases D.lit k <;> rfl

theorem lits_lists {D : Source} {P : List Fact} {H : Fact → Prop} (ov : Lists D.lit D.S.lits P H) : Lits D.setting P := by
  intro k fs e f hf
  subst hf
  rw [setting_lits] at e
  split at e
  · rename_i l
    rw [← Option.some.inj e, List.mem_filter, ov.const f l]
    simp
  · cases e

/-! ## The rules of a stage -/

section
variable {D : Source}

/-- The rules that a stage is of: a level's own, or the groups of its folds. -/
def Source.rulesOf (D : Source) (s : Nat) : List Join.JRule :=
  if s % 2 = 1 then D.rulesAt (s / 2) else (D.foldsAt (s / 2)).map fun p => groupRule p.1 p.2

theorem rulesOf_odd (m : Nat) : D.rulesOf (m + m + 1) = D.rulesAt m := by
  rw [Source.rulesOf, ite_eq_left (by omega), show (m + m + 1) / 2 = m by omega]

theorem rulesOf_even (m : Nat) : D.rulesOf (m + m) = (D.foldsAt m).map fun p => groupRule p.1 p.2 := by
  rw [Source.rulesOf, ite_eq_right (by omega), show (m + m) / 2 = m by omega]

theorem staged_of {s : Nat} (hs : 4 ≤ s) (r : Join.JRule) (only : Option Form) : (s, r, only) ∈ D.staged ↔ only = none ∧ r ∈ D.rulesOf s := by
  rcases Nat.mod_two_eq_zero_or_one s with e | e
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + m := ⟨s / 2, by omega⟩
    rw [rulesOf_even]; exact staged_groups (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + m + 1 := ⟨s / 2, by omega⟩
    rw [rulesOf_odd]; exact staged_rules (by omega)

/-- What the rules of a level conclude of facts in their said legs, and where facts stand in their way, as the method
says it: what the definitions answer, and what is meant of facts that no definition is written for. -/
def Source.drawn (D : Source) (Q N : List Fact) (R : List Join.JRule) : List Fact := R.flatMap fun r =>
  if Join.safeB { r with legs := saidOf r } then (saidOf r).flatMap fun l => if D.lit l.ft then [] else Join.deriveFrom Q N (fromLeg r l) else []

def Source.opposed (D : Source) (Q N : List Fact) (R : List Join.JRule) : List Fact := R.flatMap fun r =>
  if Join.safeB { r with legs := saidOf r } then (negLegs r).flatMap fun l => if D.lit l.ft then [] else Join.deriveFrom Q N (fromStop r l) else []

private theorem mem_legs {R : List Join.JRule} {legs : Join.JRule → List Join.Leg} {from' : Join.JRule → Join.Leg → List Fact} {x : Fact} :
    (x ∈ R.flatMap fun r => if Join.safeB { r with legs := saidOf r } then (legs r).flatMap fun l => if D.lit l.ft then [] else from' r l else []) ↔
      ∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ legs r, D.lit l.ft = false ∧ x ∈ from' r l := by
  rw [List.mem_flatMap]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [← Join.safeB_iff]
  by_cases h : Join.safeB { r with legs := saidOf r } = true
  · simp only [h, ↓reduceIte, true_and, List.mem_flatMap]
    refine exists_congr fun l => and_congr_right fun _ => ?_
    by_cases k : D.lit l.ft = true <;> simp [k]
  · simp [h]

theorem mem_drawnBy {Q N : List Fact} {R : List Join.JRule} {x : Fact} : x ∈ D.drawn Q N R ↔
    ∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ saidOf r, D.lit l.ft = false ∧ x ∈ Join.deriveFrom Q N (fromLeg r l) :=
  mem_legs (from' := fun r l => Join.deriveFrom Q N (fromLeg r l))

theorem mem_opposedBy {Q N : List Fact} {R : List Join.JRule} {x : Fact} : x ∈ D.opposed Q N R ↔
    ∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ negLegs r, D.lit l.ft = false ∧ x ∈ Join.deriveFrom Q N (fromStop r l) :=
  mem_legs (from' := fun r l => Join.deriveFrom Q N (fromStop r l))

/-- What is drawn from facts in a leg is concluded of facts held or of these. -/
theorem leg_body {Q N : List Fact} {H : Fact → Prop} (ov : Lists D.lit D.S.lits Q H) (hN : ∀ f ∈ N, D.lit f.1 = false) {r : Join.JRule}
    (hs : Join.Safe { r with legs := saidOf r }) {l : Join.Leg} (hl : l ∈ saidOf r) {x : Fact} (h : x ∈ Join.deriveFrom Q N (fromLeg r l)) :
    ∃ σ, ReadsBy D.lit D.S.lits r σ ∧ (∀ b ∈ (instBy D.lit r σ).body, H b ∨ b ∈ N) ∧ (instBy D.lit r σ).head = x := by
  have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
  have sf := fromLeg_saidFirst hl hs
  obtain ⟨σ, hlD, hb, hn, hc, rfl⟩ := deriveFrom_sound sf.1 sf.2.1 sf.2.2.1 h
  have body : ∀ b ∈ (instOf r σ).body, b ∈ Q ∨ b ∈ N := fun b hb' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
    rcases List.mem_cons.mp ((hm x).mpr hx) with rfl | hx
    · exact .inr hlD
    · exact .inl (hb x hx)
  refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb k => ?_, fun f k st hf => ?_⟩, fun b hb => ?_, rfl⟩
  · rcases body b hb with h | h
    · exact (ov.const b k).mp h
    · rw [hN b h] at k; cases k
  · obtain ⟨x, hx, τ, ht, rfl⟩ := st
    exact hn x hx τ (fun y hy => ht y ((hm y).mp hy)) ((ov.const _ k).mpr hf)
  · obtain ⟨hb, k⟩ := List.mem_filter.mp hb
    rcases body b hb with h | h
    · exact .inl ((ov.held b (by simpa using k)).mp h)
    · exact .inr h

/-- What folds and rules give again of a fact is what its own level says. -/
theorem comes_folds (ord : D.Ordered) {Q : List Fact} {H : Fact → Prop} (ov : Lists D.lit D.S.lits Q H) {x : Fact} {m : Nat} (hx : D.app.lev x = some m) :
    (∃ p ∈ D.folds, x ∈ p.1.derive Q) ↔ ∃ t, D.app.fold m H t x := by
  have one := fun (p : ARule × Nat) (hp : p ∈ D.folds) (t : Fact) => facts_folds (a := p.1) (i := p.2) (t := t) (x := x) ov (ord.safe p hp) (ord.first.2 p hp) (ord.sym p hp)
  have lev : D.level x.1 = m := (Source.lev_some.mp hx).2
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨k, hk, hf⟩ := mem_derive.mp h
    have f := (one p hp ((groupRule p.1 p.2).head, k)).mpr ⟨rfl, hk, hf⟩
    obtain ⟨q, hq, _, e⟩ := foldsTo_head _ _ f
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨q, hq, rest⟩ := f
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨_, _, List.mem_filter.mpr ⟨hp, by have e : x.1 = p.1.head := e; rw [← e]; simpa using lev⟩, rest⟩
  · rintro ⟨t, p, hp, rest⟩
    have hp := (List.mem_filter.mp hp).1
    obtain ⟨_, hk, hf⟩ := (one p hp t).mp ⟨(p.1, p.2), List.mem_singleton.mpr rfl, rest⟩
    exact ⟨p, hp, mem_derive.mpr ⟨_, hk, hf⟩⟩

theorem comes_rules (ord : D.Ordered) {Q : List Fact} {H : Fact → Prop} (ov : Lists D.lit D.S.lits Q H) {x : Fact} {m : Nat} (hx : D.app.lev x = some m) :
    (∃ r ∈ D.S.rules, Join.Safe { r with legs := saidOf r } ∧ x ∈ Join.derive Q r) ↔ ∃ g, FiresIn (D.app.rules m) H g ∧ g.head = x := by
  have lev : D.level x.1 = m := (Source.lev_some.mp hx).2
  constructor
  · rintro ⟨r, hr, _, h⟩
    obtain ⟨σ, f, e⟩ := (mem_derive_fires (ord.first.1 r hr)).mp h
    refine ⟨_, (firesIn_by ov).mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, σ, f, rfl⟩, e.symm⟩
    have e : x.1 = r.head := congrArg (·.1) e
    rw [← e]; simpa using lev
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨r, hr, σ, f, rfl⟩ := (firesIn_by ov).mp hg
    have hr := (List.mem_filter.mp hr).1
    exact ⟨r, hr, f.1.1, (mem_derive_fires (ord.first.1 r hr)).mpr ⟨σ, f, rfl⟩⟩

end

/-! ## What the definitions say -/

/-- A fact that definitions are written for: of a fact type of the app, whose facts no schema gives, with a value at the
role it is looked up at, and of a name that the compile wrote. -/
structure Fit (D : Source) (f : Fact) : Prop where
  typed : f.1 ∈ D.types
  placed : Placed D.ix f
  free : D.lit f.1 = false
  wide : heldAt D.setting f.1 < f.2.length

section
variable (D : Source) (role : String → Nat → List String → List (List String)) (all : String → List (List String))

/-- What an app reads of a state of the store, and the facts of that state. -/
def Source.read (S : St) : String → Option Nat → List String → List Fact := readIn D.lit D.S.lits role all S

def Source.pop (F : List Fact) (S : St) : List Fact := factsIn D.lit D.S.lits F S

/-- What gives a fact again: that it is entered, a fold, or a rule. -/
def Source.Comes (O E : Fact → Prop) (S : St) (x : Fact) : Prop := ∃ m, D.app.lev x = some m ∧
  (E x ∨ (∃ t, D.app.fold m (S.holds O) t x) ∨ ∃ g, FiresIn (D.app.rules m) (S.holds O) g ∧ g.head = x)

open Classical in
/-- **What the definitions of an app answer of facts that they are written for.** Of others, which no write asks of, it is
what the method says. -/
noncomputable def Source.family (O E : Fact → Prop) (F : List Fact) (gives : St → Form → List Fact → List Fact) : Family where
  froms s S N := if 4 ≤ s ∧ ∀ f ∈ N, Fit D f then
      spoken (fun f => "from " ++ cellOf D.ix f) "from " (ofStage s (D.saids D.ix)) (fun a N => a.says (joinAt D.setting (D.read role all S)) (gives S) N) N
    else D.drawn (D.pop F S) (N.filter fun f => !D.lit f.1) (D.rulesOf s)
  against s S N := if 4 ≤ s ∧ ∀ f ∈ N, Fit D f then
      spoken (fun f => "against " ++ cellOf D.ix f) "against " (ofStage s (D.denieds D.ix)) (fun a N => a.says (joinAt D.setting (D.read role all S)) (gives S) N) N
    else D.opposed (D.pop F S) N (D.rulesOf s)
  again S N := if ∀ f ∈ N, Fit D f then
      spoken (fun f => "again " ++ cellOf D.ix f) "again " (D.agains D.ix) (fun a N => a.says (joinAt D.setting (D.read role all S)) (gives S) N) N
    else N.filter fun x => decide (D.Comes O E S x)
  held S N := if ∀ f ∈ N, Fit D f then calledBy (fun f => "held " ++ cellOf D.ix f) N (heldOut D (D.read role all S))
    else N.filter fun x => decide (S.holds O x)
  fold S T := folded D (D.read role all S) T

/-- A finite set of facts that a change can reach, and one of the groups it can: what follows of facts stored or reached
is reached, and definitions are written for each. -/
structure Source.Closed (O : Fact → Prop) (U W : List Fact) : Prop where
  fit : ∀ f ∈ U, Fit D f
  rules : ∀ m g, D.app.rules m g → (∀ b ∈ g.body, O b ∨ b ∈ U) → g.head ∈ U
  groups : ∀ m g, D.app.groups m g → (∀ b ∈ g.body, O b ∨ b ∈ U) → g.head ∈ W
  folds : ∀ H : Fact → Prop, (∀ f, H f → O f ∨ f ∈ U) → ∀ m, ∀ t ∈ W, ∀ x, D.app.fold m H t x → x ∈ U
  named : ∀ t ∈ W, ∃ p ∈ D.folds, t.1 = (seedOf p).ft

/-- What a compile gives beside rules (the members of a type, the first Status), said of the facts asked: each gives
those that By says, and together they give what is entered now, while the facts of the levels below stand as after the
change. -/
structure Source.Gives (O E M Was : Fact → Prop) (gives : St → Form → List Fact → List Fact) (By : St → Form → Fact → Prop) : Prop where
  each : ∀ p ∈ D.given, ∀ S N x, x ∈ gives S p.2 N ↔ x ∈ N ∧ By S p.2 x
  entered : ∀ S x m, D.app.lev x = some m → (∀ y, (∀ n, D.app.lev y = some n → n < m) → (S.holds O y ↔ M y)) →
    (∀ y, D.app.lev y = some m → S.holds O y → M y) → ¬ S.holds O x → Was x → (∀ y, D.app.lev y = some m → E y → Was y ∨ S.holds O y) →
    ((∃ f, (cellOf D.ix x, f) ∈ D.given ∧ By S f x) ↔ E x)

end

section
variable {D : Source} (ord : D.Ordered) {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
  {O E M Was : Fact → Prop} {F U W : List Fact} {gives : St → Form → List Fact → List Fact}
  {J : Calc} {Pl : String × Option Nat → Prop} {db : Obj} {w : String → Option Nat} (a : Stored J Pl db w O role all)
  (hF : ∀ f, f ∈ F ↔ O f)

theorem Source.lits_lit (D : Source) : ∀ c ∈ D.S.lits, D.lit c.1 = true := fun c hc => List.any_eq_true.mpr ⟨c, hc, by simp⟩

include hF in
theorem pop_lists (S : St) : Lists D.lit D.S.lits (D.pop F S) (S.holds O) := lists_in D.lits_lit hF S

include a hF in
theorem read_joins (S : St) (N : List Fact) (q : Join.JRule) (x : Fact) :
    x ∈ joinAt D.setting (D.read role all S) N q ↔ x ∈ Join.deriveFrom (D.pop F S) N q :=
  mem_joinAt (reads_in a D.lits_lit hF S) (lits_lists (pop_lists hF S)) x

include a hF

theorem family_from {s : Nat} {S : St} {N : List Fact} (hN : ∀ x ∈ N, S.holds O x) {x : Fact} :
    x ∈ (D.family role all O E F gives).froms s S N ↔
      ∃ g, FiresIn (instsBy D.lit D.S.lits (D.rulesOf s)) (S.holds O) g ∧ (∃ b ∈ g.body, b ∈ N) ∧ g.head = x := by
  classical
  have ov := pop_lists (D := D) hF S
  show x ∈ (if _ then _ else _) ↔ _
  split
  · rename_i h
    have := mem_from (D := D) (gives := gives S) (read_joins a hF S) (by rw [lit_contains]; exact ov) h.1 (staged_of h.1) (N := N)
      (fun x hx => (ov.held x (h.2 x hx).free).mpr (hN x hx)) (fun x hx => (h.2 x hx).placed) (p := "from ") (x := x)
    rw [lit_contains] at this
    exact this
  · have free : ∀ x ∈ N.filter (fun f => !D.lit f.1), D.lit x.1 = false ∧ x ∈ N := fun x hx => by
      obtain ⟨h, k⟩ := List.mem_filter.mp hx
      exact ⟨by simpa using k, h⟩
    rw [mem_drawnBy, mem_drawn ov fun x hx => (ov.held x (free x hx).1).mpr (hN x (free x hx).2)]
    refine exists_congr fun g => and_congr_right fun hg => and_congr_left fun _ => exists_congr fun b => and_congr_right fun hb => ?_
    obtain ⟨⟨r, _, σ, _, rfl⟩, _⟩ := hg
    exact ⟨fun h => (free b h).2, fun h => List.mem_filter.mpr ⟨h, (List.mem_filter.mp hb).2⟩⟩

theorem family_against {s : Nat} {S : St} {N : List Fact} {x : Fact} :
    x ∈ (D.family role all O E F gives).against s S N ↔
      ∃ g, FiresIn (instsBy D.lit D.S.lits (D.rulesOf s)) (S.holds O) g ∧ (∃ f ∈ N, g.stops f) ∧ g.head = x := by
  classical
  have ov := pop_lists (D := D) hF S
  show x ∈ (if _ then _ else _) ↔ _
  split
  · rename_i h
    have := mem_against (D := D) (gives := gives S) (read_joins a hF S) (by rw [lit_contains]; exact ov) h.1 (staged_of h.1) (N := N)
      (fun x hx => (h.2 x hx).placed) (p := "against ") (x := x)
    rw [lit_contains] at this
    exact this
  · rw [mem_opposedBy]; exact mem_opposed ov

/-- Whatever facts are asked of, what is drawn from them is concluded of facts held or of them. -/
theorem family_body {s : Nat} {S : St} {N : List Fact} {x : Fact} (h : x ∈ (D.family role all O E F gives).froms s S N) :
    ∃ g, instsBy D.lit D.S.lits (D.rulesOf s) g ∧ (∀ b ∈ g.body, S.holds O b ∨ b ∈ N) ∧ g.head = x := by
  have ov := pop_lists (D := D) hF S
  have leg : ∀ {N' : List Fact}, (∀ f ∈ N', D.lit f.1 = false ∧ f ∈ N) → ∀ {r}, r ∈ D.rulesOf s → Join.Safe { r with legs := saidOf r } →
      ∀ {l}, l ∈ saidOf r → x ∈ Join.deriveFrom (D.pop F S) N' (fromLeg r l) →
      ∃ g, instsBy D.lit D.S.lits (D.rulesOf s) g ∧ (∀ b ∈ g.body, S.holds O b ∨ b ∈ N) ∧ g.head = x := fun hN' r hr safe l hl hx => by
    obtain ⟨σ, rd, hb, e⟩ := leg_body ov (fun f hf => (hN' f hf).1) safe hl hx
    exact ⟨_, ⟨r, hr, σ, rd, rfl⟩, fun b k => (hb b k).imp id fun k => (hN' b k).2, e⟩
  classical
  change x ∈ (if _ then _ else _) at h
  split at h
  · rename_i hs
    obtain ⟨n, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨c, p⟩, hp, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, only, st, safe, l, hl, _, _, rfl⟩ := (said_parts hs.1).mp (List.mem_filter.mp hp).1
    exact leg (fun f hf => have hf := (List.mem_filter.mp hf).1; ⟨(hs.2 f hf).free, hf⟩) ((staged_of hs.1 _ _).mp st).2 safe hl ((read_joins a hF S _ _ _).mp h)
  · obtain ⟨r, hr, safe, l, hl, _, h⟩ := mem_drawnBy.mp h
    exact leg (fun f hf => by obtain ⟨h, k⟩ := List.mem_filter.mp hf; exact ⟨by simpa using k, h⟩) hr safe hl h

include ord in
theorem family_again {By : St → Form → Fact → Prop} (giv : D.Gives O E M Was gives By) {S : St} {N : List Fact} {x : Fact} {m : Nat} (hx : D.app.lev x = some m)
    (below : ∀ y, (∀ n, D.app.lev y = some n → n < m) → (S.holds O y ↔ M y)) (same : ∀ y, D.app.lev y = some m → S.holds O y → M y)
    (not : ∀ y ∈ N, ¬ S.holds O y) (was : ∀ y ∈ N, Was y) (new : ∀ y, D.app.lev y = some m → E y → Was y ∨ S.holds O y) : x ∈ (D.family role all O E F gives).again S N ↔
      x ∈ N ∧ (E x ∨ (∃ t, D.app.fold m (S.holds O) t x) ∨ ∃ g, FiresIn (D.app.rules m) (S.holds O) g ∧ g.head = x) := by
  classical
  have ov := pop_lists (D := D) hF S
  show x ∈ (if _ then _ else _) ↔ _
  split
  · rename_i h
    refine (mem_spokenAgain ord (read_joins a hF S) (fun x hx => (h x hx).placed) fun p hp N' _ x => giv.each p hp S N' x).trans ?_
    exact and_congr_right fun hN => or_congr (giv.entered S x m hx below same (not x hN) (was x hN) new) (or_congr (comes_folds ord ov hx) (comes_rules ord ov hx))
  · rw [List.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨n, hn, h⟩
      obtain rfl : m = n := Option.some.inj (hx.symm.trans hn)
      exact h
    · exact fun h => ⟨m, hx, h⟩

theorem family_onlyAgain (ord : D.Ordered) {By : St → Form → Fact → Prop} (giv : D.Gives O E M Was gives By) {S : St} {N : List Fact} {x : Fact}
    (h : x ∈ (D.family role all O E F gives).again S N) : x ∈ N := by
  classical
  change x ∈ (if _ then _ else _) at h
  split at h
  · rename_i hN
    exact ((mem_spokenAgain ord (read_joins a hF S) (fun x hx => (hN x hx).placed) fun p hp N' _ x => giv.each p hp S N' x).mp h).1
  · exact (List.mem_filter.mp h).1

theorem family_held (ap : D.Apart) {S : St} {N : List Fact} {x : Fact} :
    x ∈ (D.family role all O E F gives).held S N ↔ x ∈ N ∧ S.holds O x := by
  classical
  have ov := pop_lists (D := D) hF S
  show x ∈ (if _ then _ else _) ↔ _
  split
  · rename_i h
    refine (mem_held ap (fun f hf => (h f hf).typed) (fun f hf => (h f hf).placed) (fun f hf => (h f hf).wide) (reads_in a D.lits_lit hF S)).trans ?_
    exact and_congr_right fun hN => ov.held x (h x hN).free
  · simp

/-- **The definitions that a compile writes say what its rules and folds do.** -/
theorem family_says (ord : D.Ordered) (ap : D.Apart) {By : St → Form → Fact → Prop} (giv : D.Gives O E M Was gives By) (closed : D.Closed O U W) :
    D.app.Says (D.family role all O E F gives) O E M Was U W where
  froms m S N hN x := by rw [family_from a hF hN, rulesOf_odd]; exact Iff.rfl
  against m S N x := by rw [family_against a hF, rulesOf_odd]; exact Iff.rfl
  froms' m S N hN x := by rw [family_from a hF hN, rulesOf_even]; exact Iff.rfl
  against' m S N x := by rw [family_against a hF, rulesOf_even]; exact Iff.rfl
  fold S T x := mem_folded ord (reads_in a D.lits_lit hF S) (lits_lists (pop_lists hF S)) (pop_lists hF S)
  again S N x m hx below same not was new := family_again ord a hF giv hx below same not was new
  onlyAgain S N x h := family_onlyAgain a hF ord giv h
  held S N x := family_held a hF ap
  reach S N hS hN m := by
    have held : ∀ b, S.holds O b → O b ∨ b ∈ U := fun b h => h.elim (fun h => .inl h.1) fun h => .inr (hS b h)
    have both : ∀ b, S.holds O b ∨ b ∈ N → O b ∨ b ∈ U := fun b h => h.elim (held b) fun h => .inr (hN b h)
    refine ⟨⟨fun x h => ?_, fun x h => ?_⟩, fun x h => ?_, fun x h => ?_⟩
    · obtain ⟨g, hg, hb, rfl⟩ := family_body a hF h
      rw [rulesOf_odd] at hg
      exact closed.rules m g hg fun b k => both b (hb b k)
    · obtain ⟨g, hg, _, rfl⟩ := (family_against a hF).mp h
      rw [rulesOf_odd] at hg
      exact closed.rules m g hg.1 fun b k => held b (hg.2.1 b k)
    · obtain ⟨g, hg, hb, rfl⟩ := family_body a hF h
      rw [rulesOf_even] at hg
      exact closed.groups m g hg fun b k => both b (hb b k)
    · obtain ⟨g, hg, _, rfl⟩ := (family_against a hF).mp h
      rw [rulesOf_even] at hg
      exact closed.groups m g hg.1 fun b k => held b (hg.2.1 b k)
  folded S T hS hT x h := by
    obtain ⟨t, ht, m, f⟩ := (mem_folded ord (reads_in a D.lits_lit hF S) (lits_lists (pop_lists hF S)) (pop_lists hF S)).mp h
    exact closed.folds _ (fun b h => h.elim (fun h => .inl h.1) fun h => .inr (hS b h)) m t (hT t ht) x f

end

end Core.Change
