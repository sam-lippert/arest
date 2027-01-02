import LambdaHost.Core.ChangeAgain
import LambdaHost.Core.ChangeLoop

/-! # Which facts a state holds, which a level concludes and which levels facts wake, as a compile writes it -/
namespace Core.Change
open Mu Algebra JoinForm
open Reach (Calc Steady)

/-- Each fact's own definition, of the facts that share it. -/
def calledBy {α : Type} (cell : Fact → String) (N : List Fact) (out : List Fact → List α) : List α :=
  (ddS ((groupsO cell N).map (·.1))).flatMap fun n => out (under cell N n)

theorem mem_called {α : Type} {cell : Fact → String} {N : List Fact} {out : List Fact → List α} {x : α} :
    x ∈ calledBy cell N out ↔ ∃ f ∈ N, x ∈ out (under cell N (cell f)) := by
  simp only [calledBy, List.mem_flatMap, mem_names]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, h⟩ => ⟨f, hf, h⟩, fun ⟨f, hf, h⟩ => ⟨_, ⟨f, hf, rfl⟩, h⟩⟩

/-- The fact type of facts that share a definition: that of the first. -/
def sharedType (N : List Fact) : String := (N.head?.map (·.1)).getD ""

section
variable {J : Calc} (hJ : Steady J) {D : Source}
include hJ

/-- What the facts' own definitions answer, each asked with the facts that share it. -/
theorem called_run {word : String} {M : Obj} {N : List Fact} {out : List Fact → List Obj}
    (few : N.length < 2 ^ 61) (at' : ∀ f ∈ N, Placed D.ix f)
    (say : ∀ f ∈ N, J.C (word ++ cellOf D.ix f) (.q [popObj (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f)), M])
      (.q (out (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f))))) :
    J.R (callF (D.apart.map (·.1)) word) (.q [popObj N, M]) (.q (calledBy (fun f => word ++ cellOf D.ix f) N out)) := by
  have cell : cellName (D.apart.map (·.1)) word = fun f => word ++ cellOf D.ix f := funext fun f => cellName_eq D word f
  have := callO_run hJ (apart := D.apart.map (·.1)) (p := word) (D := N) (M := M)
    (out := fun n => out (under (cellName (D.apart.map (·.1)) word) N n)) few
    (fun f hf h => by obtain ⟨vs, e⟩ := ix_apart.mp h; exact (at' f hf vs e).1) (fun f hf => by rw [cell]; exact say f hf)
  rw [cell] at this
  exact this

end

/-- No two fact types share a definition's name. -/
def Source.Apart (D : Source) : Prop := ∀ k k' c, (k, c) ∈ D.cells D.ix → (k', c) ∈ D.cells D.ix → k = k'

section
variable {D : Source} (ap : D.Apart) {N : List Fact} (typed : ∀ f ∈ N, f.1 ∈ D.types) (at' : ∀ f ∈ N, Placed D.ix f)
include ap typed at'

/-- The facts that share a definition are of one fact type. -/
theorem under_type {word : String} {f g : Fact} (hf : f ∈ N) (hg : g ∈ under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f)) : g.1 = f.1 := by
  obtain ⟨hg, e⟩ := List.mem_filter.mp hg
  have e : cellOf D.ix g = cellOf D.ix f := (String.append_right_inj word).mp (beq_iff_eq.mp e)
  exact ap _ _ _ (e ▸ cell_of (typed g hg) (at' g hg)) (cell_of (typed f hf) (at' f hf))

theorem type_under {word : String} {f : Fact} (hf : f ∈ N) : sharedType (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f)) = f.1 := by
  cases e : under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f) with
  | nil =>
    have : f ∈ under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f) := List.mem_filter.mpr ⟨hf, by simp⟩
    rw [e] at this; cases this
  | cons g gs => exact under_type ap typed at' hf (by rw [e]; exact List.mem_cons_self)

end

/-! ## Which of the facts given a state holds -/

/-- Of facts that share a definition, those that are among what the store reads by their values at the role that their fact
type is looked up at. -/
def heldOut (D : Source) (read : String → Option Nat → List String → List Fact) (N : List Fact) : List Fact :=
  N.filter fun f => !decide (f ∈ N.filter fun f => !decide (f ∈ read (sharedType N) (some (heldAt D.setting (sharedType N)))
    (ddS (N.map fun f => f.2[heldAt D.setting (sharedType N)]?.getD ""))))

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) (ap : D.Apart) {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact} (rd : Reader J D.asks X P read)
  {N : List Fact} (few : N.length < 2 ^ 61) (typed : ∀ f ∈ N, f.1 ∈ D.types) (at' : ∀ f ∈ N, Placed D.ix f)
  (wide : ∀ f ∈ N, heldAt D.setting f.1 < f.2.length)
include hJ here ap rd few typed at' wide

theorem held_run : J.R (callF (D.apart.map (·.1)) "held ") (.q [popObj N, X])
    (popObj (calledBy (fun f => "held " ++ cellOf D.ix f) N (heldOut D read))) := by
  have := called_run hJ (D := D) (word := "held ") (M := X) (out := fun N => (heldOut D read N).map Fact.obj) few at' fun f hf => by
    have k := type_under ap typed at' (word := "held ") hf
    have one := fun g hg => under_type ap typed at' (word := "held ") (g := g) hf hg
    have sub : ∀ g ∈ under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f), g ∈ N := fun g hg => (List.mem_filter.mp hg).1
    have fewU : (under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f)).length < 2 ^ 61 := Nat.lt_of_le_of_lt (List.length_filter_le _ _) few
    generalize under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f) = G at *
    refine hJ.said (held_stands here (cell_of (typed f hf) (at' f hf))) ?_
    show J.R (Made.heldSaid f.1 (heldAt D.setting f.1)) (.q [popObj G, X]) (popObj (heldOut D read G))
    unfold heldOut
    rw [k]
    have vals : J.R (.comp (.prim "dedup") (.comp (.alpha (.sel (heldAt D.setting f.1 + 2))) (.sel 1))) (.q [popObj G, X])
        (.q ((ddS (G.map fun f' => f'.2[heldAt D.setting f.1]?.getD "")).map .a)) := by
      have col : J.R (Reach.each (.sel (heldAt D.setting f.1 + 2)) (.sel 1)) (.q [popObj G, X])
          (.q (G.map fun f' => .a (f'.2[heldAt D.setting f.1]?.getD ""))) :=
        .comp hJ (.pure hJ rfl rfl) (.each hJ fun g hg => .pure hJ rfl (by
          have w := wide g (sub g hg)
          rw [one g hg] at w
          show evF (.sel (heldAt D.setting f.1 + 2)) (.q (.a g.1 :: g.2.map .a)) = _
          rw [evF_sel]
          simp [w]))
      have := Reach.Calc.R.dedup hJ col (by rw [List.length_map]; omega)
      rw [show (G.map fun f' => Obj.a (f'.2[heldAt D.setting f.1]?.getD "")) = (G.map fun f' => f'.2[heldAt D.setting f.1]?.getD "").map .a by
        rw [List.map_map]; rfl, dedupL_atoms] at this
      exact this
    exact .comp hJ (.pair hJ (.pure hJ rfl rfl) (.comp hJ (.pair hJ vals (.pure hJ rfl rfl)) (rd.run _ _ _ (asks_held (typed f hf)))))
      (.comp hJ (.pair hJ (.pure hJ rfl rfl) (.pure hJ diffF_noDedup (diffF_facts G _))) (.pure hJ diffF_noDedup (diffF_facts G _)))
  have e : popObj (calledBy (fun f => "held " ++ cellOf D.ix f) N (heldOut D read)) =
      .q (calledBy (fun f => "held " ++ cellOf D.ix f) N fun N => (heldOut D read N).map Fact.obj) := by
    rw [calledBy, calledBy, popObj, List.map_flatMap]
  rw [e]; exact this

omit hJ here rd few in
/-- **The facts held are those asked that the state holds.** -/
theorem mem_held {asks : List (String × Option Nat)} (rd : Reader J asks X P read) {x : Fact} : x ∈ calledBy (fun f => "held " ++ cellOf D.ix f) N (heldOut D read) ↔ x ∈ N ∧ x ∈ P := by
  rw [mem_called]
  have out : ∀ {f}, f ∈ N → (x ∈ heldOut D read (under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f)) ↔
      x ∈ under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f) ∧ x ∈ P) := fun {f} hf => by
    have k := type_under ap typed at' (word := "held ") hf
    have one := fun g hg => under_type ap typed at' (word := "held ") (g := g) hf hg
    have sub : ∀ g ∈ under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f), g ∈ N := fun g hg => (List.mem_filter.mp hg).1
    generalize under (fun f => "held " ++ cellOf D.ix f) N ("held " ++ cellOf D.ix f) = G at *
    simp only [heldOut, k, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Classical.not_not]
    refine and_congr_right fun h => ⟨fun r => (rd.sub _ _ _ _ (r h)).1, fun p _ => rd.at' _ _ _ _ p (one x h) ?_⟩
    have w := wide x (sub x h)
    rw [one x h] at w
    exact mem_ddS.mpr (List.mem_map.mpr ⟨x, h, by simp [Reach.valueAt?]⟩)
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨h, p⟩ := (out hf).mp h
    exact ⟨(List.mem_filter.mp h).1, p⟩
  · rintro ⟨hx, p⟩
    exact ⟨x, hx, (out hx).mpr ⟨List.mem_filter.mpr ⟨hx, by simp⟩, p⟩⟩

end

/-! ## The levels that facts are concluded at, and that they wake -/

/-- Of facts that share a definition, each with the level it is concluded at, where anything concludes it. -/
def ownOut (D : Source) (N : List Fact) : List (Nat × Fact) := match D.ownAt (sharedType N) with
  | some n => N.map (n, ·)
  | none => []

/-- The levels that facts that share a definition wake. -/
def wakeOut (D : Source) (N : List Fact) : List Nat := (N.head?.map fun f => D.wakesAt (cellOf D.ix f)).getD []

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) (ap : D.Apart) {X : Obj}
  {N : List Fact} (few : N.length < 2 ^ 61) (typed : ∀ f ∈ N, f.1 ∈ D.types) (at' : ∀ f ∈ N, Placed D.ix f)

include hJ here ap few typed at' in
theorem own_run : J.R (callF (D.apart.map (·.1)) "own ") (.q [popObj N, X])
    (ownO (calledBy (fun f => "own " ++ cellOf D.ix f) N (ownOut D))) := by
  have := called_run hJ (D := D) (word := "own ") (M := X) (out := fun N => (ownOut D N).map fun p => .q [.n p.1, p.2.obj]) few at' fun f hf => by
    have k := type_under ap typed at' (word := "own ") hf
    generalize under (fun f => "own " ++ cellOf D.ix f) N ("own " ++ cellOf D.ix f) = G at *
    refine hJ.said (own_stands here (cell_of (typed f hf) (at' f hf))) ?_
    unfold ownOut
    rw [k]
    cases D.ownAt f.1 with
    | none => exact Reach.Calc.R.const hJ
    | some n =>
      rw [List.map_map]
      exact Reach.Calc.R.comp hJ (.pure hJ (f := .sel 1) rfl rfl) (.each hJ (enc := Fact.obj) (out := fun f => .q [.n n, f.obj]) fun g _ => .pair hJ (.const hJ) (.pure hJ rfl (by rw [evF_prim, prim_id])))
  have e : ownO (calledBy (fun f => "own " ++ cellOf D.ix f) N (ownOut D)) =
      .q (calledBy (fun f => "own " ++ cellOf D.ix f) N fun N => (ownOut D N).map fun p => .q [.n p.1, p.2.obj]) := by
    rw [calledBy, calledBy, ownO, List.map_flatMap]
  rw [e]; exact this

include ap typed at' in
/-- **A fact's own level is that of its fact type, where anything concludes it.** -/
theorem mem_own {m : Nat} {x : Fact} : (m, x) ∈ calledBy (fun f => "own " ++ cellOf D.ix f) N (ownOut D) ↔ x ∈ N ∧ D.ownAt x.1 = some m := by
  rw [mem_called]
  have out : ∀ {f}, f ∈ N → ((m, x) ∈ ownOut D (under (fun f => "own " ++ cellOf D.ix f) N ("own " ++ cellOf D.ix f)) ↔
      x ∈ under (fun f => "own " ++ cellOf D.ix f) N ("own " ++ cellOf D.ix f) ∧ D.ownAt x.1 = some m) := fun {f} hf => by
    have k := type_under ap typed at' (word := "own ") hf
    have one := fun g hg => under_type ap typed at' (word := "own ") (g := g) hf hg
    generalize under (fun f => "own " ++ cellOf D.ix f) N ("own " ++ cellOf D.ix f) = G at *
    unfold ownOut
    rw [k]
    cases e : D.ownAt f.1 with
    | none =>
      refine ⟨fun h => (List.not_mem_nil h).elim, fun ⟨h, e'⟩ => ?_⟩
      rw [one x h, e] at e'; cases e'
    | some n =>
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨g, hg, rfl, rfl⟩; exact ⟨hg, by rw [one g hg, e]⟩
      · rintro ⟨h, e'⟩
        rw [one x h, e] at e'
        exact ⟨x, h, Option.some.inj e', rfl⟩
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨h, p⟩ := (out hf).mp h
    exact ⟨(List.mem_filter.mp h).1, p⟩
  · rintro ⟨hx, p⟩
    exact ⟨x, hx, (out hx).mpr ⟨List.mem_filter.mpr ⟨hx, by simp⟩, p⟩⟩

/-- The facts that share a definition have one name. -/
theorem wake_under {word : String} {f : Fact} (hf : f ∈ N) :
    wakeOut D (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f)) = D.wakesAt (cellOf D.ix f) := by
  cases e : under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f) with
  | nil =>
    have : f ∈ under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f) := List.mem_filter.mpr ⟨hf, by simp⟩
    rw [e] at this; cases this
  | cons g gs =>
    have : g ∈ under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f) := by rw [e]; exact List.mem_cons_self
    have : cellOf D.ix g = cellOf D.ix f := (String.append_right_inj word).mp (beq_iff_eq.mp (List.mem_filter.mp this).2)
    simp [wakeOut, this]

include hJ here few typed at' in
theorem wakes_run : J.R (callF (D.apart.map (·.1)) "wakes ") (.q [popObj N, X])
    (numsO (calledBy (fun f => "wakes " ++ cellOf D.ix f) N (wakeOut D))) := by
  have := called_run hJ (D := D) (word := "wakes ") (M := X) (out := fun N => (wakeOut D N).map .n) few at' fun f hf => by
    rw [wake_under (word := "wakes ") hf]
    exact hJ.said (wakes_stands here (cell_of (typed f hf) (at' f hf))) (Reach.Calc.R.const hJ)
  have e : numsO (calledBy (fun f => "wakes " ++ cellOf D.ix f) N (wakeOut D)) =
      .q (calledBy (fun f => "wakes " ++ cellOf D.ix f) N fun N => (wakeOut D N).map .n) := by
    rw [calledBy, calledBy, numsO, List.map_flatMap]
  rw [e]; exact this

theorem mem_wakes {m : Nat} : m ∈ calledBy (fun f => "wakes " ++ cellOf D.ix f) N (wakeOut D) ↔ ∃ f ∈ N, m ∈ D.wakesAt (cellOf D.ix f) := by
  rw [mem_called]
  exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, wake_under (word := "wakes ") hf ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (wake_under (word := "wakes ") hf).symm ▸ h⟩⟩

end

end Core.Change
