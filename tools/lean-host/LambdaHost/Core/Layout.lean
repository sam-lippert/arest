import Std

/-!
The host supplies measured extents. The pure part assigns half-open
intervals to tracks and places an ordered list in a scrolling region.
All lengths are in the same logical unit. A collapsed track may be zero.
A visible control must also fit the interaction mode's minimum target.
-/
namespace Core.Layout

/-- Both row and column spans end at a track boundary, exclusive. -/
structure Span where
  first : Nat
  stop : Nat

def Span.valid (s : Span) (sizes : List Nat) : Prop :=
  s.first < s.stop ∧ s.stop ≤ sizes.length

def edge (sizes : List Nat) (i : Nat) : Nat := (sizes.take i).sum

theorem monotone (sizes : List Nat) {i j : Nat} (h : i ≤ j) : edge sizes i ≤ edge sizes j := by
  unfold edge
  have he := List.take_append_drop i (sizes.take j)
  rw [List.take_take, Nat.min_eq_left h] at he
  exact Nat.le.intro (by rw [← List.sum_append, he])

theorem span (sizes : List Nat) (s : Span) (hs : s.valid sizes) :
    edge sizes s.first ≤ edge sizes s.stop ∧ edge sizes s.stop ≤ sizes.sum := by
  exact ⟨monotone sizes (Nat.le_of_lt hs.1), by
    simpa [edge] using monotone sizes hs.2⟩

/-- Insets, gap between rows, density and minimum hit size. -/
structure Profile where
  inset : Nat
  gap : Nat
  density : Nat
  hit : Nat

variable {α : Type}

structure Placed (α : Type) where
  item : α
  x : Nat
  y : Nat
  width : Nat
  height : Nat

def Profile.height (p : Profile) (desired : Nat) := max (max p.hit p.density) desired

def Profile.pitch (p : Profile) (desired : Nat) := p.height desired + p.gap

def extent (p : Profile) (measure : α → Nat) (xs : List α) :=
  (xs.map (fun x => p.pitch (measure x))).sum

/-- The width is the inner width, after the two insets. The scrollable
extent includes half a gap before the first row, the remainder after the last. -/
def flow (p : Profile) (width : Nat) (measure : α → Nat) (start : Nat) : List α → List (Placed α)
  | [] => []
  | x :: xs =>
    ⟨x, p.inset, start + p.gap / 2, width, p.height (measure x)⟩ ::
      flow p width measure (start + p.pitch (measure x)) xs

def Fits (p : Profile) (width start stop : Nat) (measure : α → Nat) (rs : List (Placed α)) : Prop :=
  (∀ r ∈ rs, p.inset ≤ r.x ∧ r.x + r.width + p.inset ≤ width + 2 * p.inset ∧
    start ≤ r.y ∧ r.y + r.height ≤ stop ∧ p.hit ≤ r.width ∧ p.hit ≤ r.height ∧
    p.density ≤ r.height ∧ measure r.item ≤ r.height) ∧
  rs.Pairwise (fun a b => a.y + a.height + p.gap ≤ b.y)

theorem recover (p : Profile) (w : Nat) (m : α → Nat) (start : Nat) (xs : List α) :
    (flow p w m start xs).map Placed.item = xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [flow, ih]

theorem fits (p : Profile) (w : Nat) (m : α → Nat) (start : Nat) (xs : List α) (hw : p.hit ≤ w) :
    Fits p w start (start + extent p m xs) m (flow p w m start xs) ∧
    ∀ r ∈ flow p w m start xs, start + p.gap / 2 ≤ r.y := by
  induction xs generalizing start with
  | nil => simp [flow, Fits]
  | cons x xs ih =>
    obtain ⟨⟨bounds, sep⟩, lower⟩ := ih (start + p.pitch (m x))
    have size : extent p m (x :: xs) = p.pitch (m x) + extent p m xs := by simp [extent]
    rw [size, flow]
    refine ⟨⟨?_, List.pairwise_cons.mpr ⟨?_, sep⟩⟩, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [Profile.pitch, Profile.height]
        omega
      · obtain ⟨a,b,c,d,e,f,g,h⟩ := bounds r hr
        exact ⟨a,b,by omega,by omega,e,f,g,h⟩
    · intro r hr
      have := lower r hr
      simp only [Profile.pitch] at *
      omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · have := lower r hr
        omega

/-- A change of one row leaves the prefix in place. The suffix needs
only its starting offset. In particular an equal pitch preserves it. -/
theorem split (p : Profile) (w : Nat) (m : α → Nat) (start : Nat) (xs ys : List α) :
    flow p w m start (xs ++ ys) =
      flow p w m start xs ++ flow p w m (start + extent p m xs) ys := by
  induction xs generalizing start with
  | nil => simp [extent, flow]
  | cons x xs ih => simp [flow, ih, extent, Nat.add_assoc]

theorem replace (p : Profile) (w : Nat) (m : α → Nat) (xs ys : List α) (a b : α)
    (h : p.pitch (m a) = p.pitch (m b)) :
    ∃ before after : List (Placed α), ∃ old next,
      flow p w m 0 (xs ++ a :: ys) = before ++ old :: after ∧
      flow p w m 0 (xs ++ b :: ys) = before ++ next :: after ∧
      old.item = a ∧ next.item = b ∧ before.length = xs.length := by
  rw [split, split p w m 0 xs (b :: ys), flow, flow, h]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by simpa using congrArg List.length (recover p w m 0 xs)⟩

structure Correct : Prop where
  bounds : ∀ sizes s, Span.valid s sizes →
    edge sizes s.first ≤ edge sizes s.stop ∧ edge sizes s.stop ≤ sizes.sum
  disjoint : ∀ sizes s t, Span.valid s sizes → Span.valid t sizes →
    s.stop ≤ t.first → edge sizes s.stop ≤ edge sizes t.first
  ordered : ∀ {α : Type} p w (m : α → Nat) start xs, (flow p w m start xs).map Placed.item = xs
  contained : ∀ {α : Type} p w (m : α → Nat) start xs, p.hit ≤ w →
    Fits p w start (start + extent p m xs) m (flow p w m start xs)
  localChange : ∀ {α : Type} (p : Profile) w (m : α → Nat) (xs ys : List α) a b,
    p.pitch (m a) = p.pitch (m b) →
    ∃ before after : List (Placed α), ∃ old next,
      flow p w m 0 (xs ++ a :: ys) = before ++ old :: after ∧
      flow p w m 0 (xs ++ b :: ys) = before ++ next :: after ∧
      old.item = a ∧ next.item = b ∧ before.length = xs.length

theorem correct : Correct :=
  ⟨span, fun sizes _ _ _ _ h => monotone sizes h, recover,
    fun p w m start xs hw => (fits p w m start xs hw).1, replace⟩

end Core.Layout
