import LambdaHost.Core.ChangeRules
import LambdaHost.Core.ChangeItems

/-! # What each definition of a change is made of -/
namespace Core.Change
open Mu Algebra JoinForm Reach

/-! ## The definitions, run -/

section
variable {J : Calc} (hJ : Steady J)
include hJ

theorem catF_run {α : Type} (f : α → Form) (r : α → List Fact) {o : Obj} : ∀ (ps : List α), (∀ p ∈ ps, J.R (f p) o (popObj (r p))) →
    J.R (Core.catF (ps.map f)) o (popObj (ps.flatMap r))
  | [], _ => .const hJ
  | p :: ps, h => join_run hJ (h p List.mem_cons_self) (catF_run f r ps fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- A definition by stages answers what its forms of the stage asked do. -/
theorem stagesF_run {α : Type} (f : α → Form) (r : α → List Fact) {s : Nat} {F X : Obj} : ∀ (L : List (Nat × List α)),
    (∀ p ∈ L, p.1 = s → ∀ a ∈ p.2, J.R (f a) (.q [F, X]) (popObj (r a))) →
    J.R (stagesF (L.map fun p => (p.1, p.2.map f))) (.q [F, .q [.n s, X]]) (popObj (((L.find? (·.1 == s)).map (·.2)).getD [] |>.flatMap r))
  | [], _ => .const hJ
  | (n, as) :: L, h => by
    have test : J.R (Reach.bin "eq" (.comp (.sel 1) (.sel 2)) (.const (.n n))) (.q [F, .q [.n s, X]]) (tv (s == n)) :=
      .bin hJ rfl (.pure hJ rfl rfl) (.const hJ) (by rw [prim_eq]; simp [Obj.beq])
    refine .when hJ (b := s == n) rfl (by rw [Reach.bin, Reach.op, evF_comp, evF_pair]; show prim "eq" (.q [.n s, .n n]) = _; rw [prim_eq]; simp [Obj.beq]) (fun yes => ?_) fun no => ?_
    · obtain rfl : s = n := by simpa using yes
      rw [List.find?_cons_of_pos (by simp)]
      exact .comp hJ (.pair hJ (.pure hJ (f := .sel 1) rfl rfl) (.pure hJ (f := .comp (.sel 2) (.sel 2)) rfl rfl))
        (catF_run hJ f r as (h _ List.mem_cons_self rfl))
    · rw [List.find?_cons_of_neg (by simpa [BEq.comm] using no)]
      exact stagesF_run f r L fun p hp => h p (List.mem_cons_of_mem _ hp)

end

theorem byStage_find {α : Type} (xs : List (Nat × α)) (s : Nat) :
    (((Made.byStage xs).find? (·.1 == s)).map (·.2)).getD [] = (xs.filter (·.1 == s)).map (·.2) := by
  have find : ∀ l : List Nat, (l.map fun n => (n, (xs.filter (·.1 == n)).map (·.2))).find? (·.1 == s) =
      if s ∈ l then some (s, (xs.filter (·.1 == s)).map (·.2)) else none := by
    intro l
    induction l with
    | nil => rfl
    | cons n l ih =>
      by_cases e : n = s
      · subst e; simp
      · rw [List.map_cons, List.find?_cons_of_neg (by simpa using e), ih]
        simp [Ne.symm e]
  rw [Made.byStage, find]
  by_cases h : s ∈ (xs.map (·.1)).eraseDups
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    have : xs.filter (·.1 == s) = [] := List.filter_eq_nil_iff.mpr fun x hx e =>
      h (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, by simpa using e⟩))
    rw [this]; rfl

/-! ## The app that a source says -/

/-- The fact types whose facts are given with the schema. -/
def Source.lit (D : Source) (k : String) : Bool := D.S.lits.any (·.1 == k)

/-- The fact types that rules or aggregates conclude. -/
def Source.heads (D : Source) : List String := D.S.rules.map (·.head) ++ D.folds.map (·.1.head)

/-- The level at which a fact type's facts are concluded. -/
def Source.level (D : Source) (k : String) : Nat := levelIn D.levels k

def Source.rulesAt (D : Source) (m : Nat) : List Join.JRule := D.S.rules.filter (D.level ·.head == m)
def Source.foldsAt (D : Source) (m : Nat) : List (Agg.ARule × Nat) := D.folds.filter (D.level ·.1.head == m)

/-- The app of a schema: its rules under their assignments, and its aggregates, each at the level of what they conclude. -/
def Source.app (D : Source) : App where
  lev x := if x.1 ∈ D.heads then some (D.level x.1) else none
  rules m := instsBy D.lit D.S.lits (D.rulesAt m)
  groups m := instsBy D.lit D.S.lits ((D.foldsAt m).map fun p => groupRule p.1 p.2)
  fold m := FoldsTo D.lit D.S.lits (D.foldsAt m)

theorem filter_one {α : Type} {f : α → String} : ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x}, x ∈ xs → xs.filter (fun y => f y == f x) = [x]
  | [], _, _, h => by cases h
  | y :: xs, nd, x, h => by
    obtain ⟨hy, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.filter_cons, ite_eq_left (beq_self_eq_true _), List.filter_eq_nil_iff.mpr]
      intro z hz e
      exact hy (List.mem_map.mpr ⟨z, hz, by simpa using e⟩)
    · rw [List.filter_cons, ite_eq_right, filter_one nd h]
      intro e
      exact hy (List.mem_map.mpr ⟨x, h, (by simpa using e : f y = f x).symm⟩)

theorem one_of {α : Type} {f : α → String} {xs : List α} (nd : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (e : f x = f y) : x = y := by
  have h := filter_one nd hx
  have : y ∈ xs.filter (fun z => f z == f x) := List.mem_filter.mpr ⟨hy, by simp [e]⟩
  rw [h] at this
  exact (List.mem_singleton.mp this).symm

/-- What a compile holds of the rules it takes: none reads a fact type of a level above its own, nor denies or folds one of
its own; each binds what it concludes; its said legs come first; and its folds have names of their own. -/
structure Source.Ordered (D : Source) : Prop where
  rules : ∀ r ∈ D.S.rules, ∀ l ∈ r.legs, l.ft ∈ D.heads → D.level l.ft + (if l.neg then 1 else 0) ≤ D.level r.head
  folds : ∀ p ∈ D.folds, ∀ l ∈ p.1.jr.legs, l.ft ∈ D.heads → D.level l.ft < D.level p.1.head
  named : (D.folds.map fun p => (groupRule p.1 p.2).head).Nodup
  first : (∀ r ∈ D.S.rules, Join.saidFirst r.legs = r.legs) ∧ ∀ p ∈ D.folds, Join.saidFirst p.1.jr.legs = p.1.jr.legs
  safe : ∀ p ∈ D.folds, Join.Safe { p.1.jr with legs := saidOf p.1.jr }
  sym : ∀ p ∈ D.folds, p.1.Sym

variable {D : Source}

theorem Source.lev_some {k : String} {v : List String} {m : Nat} : D.app.lev (k, v) = some m ↔ k ∈ D.heads ∧ D.level k = m := by
  show (if k ∈ D.heads then some (D.level k) else none) = some m ↔ _
  split <;> simp_all

theorem body_leg {lit : String → Bool} {r : Join.JRule} {σ : Nat → String} {b : Fact} (h : b ∈ (instBy lit r σ).body) :
    ∃ l ∈ r.legs, l.neg = false ∧ b.1 = l.ft := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨l, (List.mem_filter.mp hl).1, saidOf_said l hl, rfl⟩

theorem stop_leg {lit : String → Bool} {r : Join.JRule} {σ : Nat → String} {f : Fact} (h : (instBy lit r σ).stops f) :
    ∃ l ∈ r.legs, l.neg = true ∧ f.1 = l.ft := by
  obtain ⟨l, a, b, c⟩ := h.2.denied
  exact ⟨l, a, b, c.symm⟩

/-- **Its levels are levels of an app.** -/
theorem Source.Ordered.stratified (h : D.Ordered) : D.app.Stratified where
  head := by
    rintro m g ⟨r, hr, σ, _, rfl⟩
    obtain ⟨hr, e⟩ := List.mem_filter.mp hr
    exact lev_some.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩), by simpa using e⟩
  body := by
    rintro m g ⟨r, hr, σ, _, rfl⟩ ⟨k, v⟩ hb n hn
    obtain ⟨hr, e⟩ := List.mem_filter.mp hr
    obtain ⟨l, hl, neg, ek⟩ := body_leg hb
    obtain ⟨a, rfl⟩ := lev_some.mp hn
    have ek : k = l.ft := ek
    subst ek
    have := h.rules r hr l hl a
    have e : D.level r.head = m := by simpa using e
    omega
  stop := by
    rintro m g ⟨r, hr, σ, _, rfl⟩ ⟨k, v⟩ hb n hn
    obtain ⟨hr, e⟩ := List.mem_filter.mp hr
    obtain ⟨l, hl, neg, ek⟩ := stop_leg hb
    obtain ⟨a, rfl⟩ := lev_some.mp hn
    have ek : k = l.ft := ek
    subst ek
    have := h.rules r hr l hl a
    have e : D.level r.head = m := by simpa using e
    simp only [neg, ↓reduceIte] at this
    omega
  bound := by
    rintro m g ⟨r, hr, σ, _, rfl⟩ ⟨k, v⟩ hb n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hp, e⟩ := List.mem_filter.mp hp
    obtain ⟨l, hl, _, ek⟩ := body_leg hb
    obtain ⟨a, rfl⟩ := lev_some.mp hn
    have ek : k = l.ft := ek
    subst ek
    have := h.folds p hp l hl a
    have e : D.level p.1.head = m := by simpa using e
    omega
  denied := by
    rintro m g ⟨r, hr, σ, _, rfl⟩ ⟨k, v⟩ hb n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hp, e⟩ := List.mem_filter.mp hp
    obtain ⟨l, hl, _, ek⟩ := stop_leg hb
    obtain ⟨a, rfl⟩ := lev_some.mp hn
    have ek : k = l.ft := ek
    subst ek
    have := h.folds p hp l hl a
    have e : D.level p.1.head = m := by simpa using e
    omega
  folds := by
    rintro m H t ⟨k, v⟩ f
    obtain ⟨p, hp, _, e⟩ := foldsTo_head _ _ f
    obtain ⟨hp, e'⟩ := List.mem_filter.mp hp
    have e : k = p.1.head := e
    subst e
    exact lev_some.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), by simpa using e'⟩
  grouped := by
    rintro m g x n H ⟨r, hr, σ, _, rfl⟩ f
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hp, e⟩ := List.mem_filter.mp hp
    obtain ⟨q, hq, e1, _⟩ := foldsTo_head _ _ f
    obtain ⟨hq, e'⟩ := List.mem_filter.mp hq
    obtain rfl := one_of (f := fun p : Agg.ARule × Nat => (groupRule p.1 p.2).head) h.named hp hq e1
    have a : D.level p.1.head = m := by simpa using e
    have b : D.level p.1.head = n := by simpa using e'
    omega
  made := fun _ _ _ _ _ same => foldsTo_made _ _ same

end Core.Change
