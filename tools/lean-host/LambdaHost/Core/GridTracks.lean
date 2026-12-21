import LambdaHost.Core.Layout

/-!
A single inner axis of a grid, in whole logical units. An Auto demand
is the result of measurement. Reserve every Absolute track before visiting
the Auto tracks in order. Positive Star weights share what remains.
The two coordinates of a grid use the same construction.
-/
namespace Core.GridTracks

inductive Track where
  | absolute (size : Nat)
  | auto (demand : Nat)
  | star (weight : Nat)
  deriving DecidableEq, Repr

def Track.fixed : Track → Nat | .absolute n => n | _ => 0
def Track.want : Track → Nat | .auto n => n | _ => 0
def Track.weight : Track → Nat | .star n => n | _ => 0

def fixed (ts : List Track) := (ts.map Track.fixed).sum
def demand (ts : List Track) := (ts.map Track.want).sum
def weight (ts : List Track) := (ts.map Track.weight).sum

/-- An axis without a Star track leaves unused room at the end. -/
def share (spare total part : Nat) := spare * part / total

/-- The difference between two cumulative floors preserves rounding
remainders, including when the remaining extent is less than the weight. -/
def size (room spare total prior : Nat) : Track → Nat
  | .absolute n => n
  | .auto n => min room n
  | .star n => share spare total (prior + n) - share spare total prior

def distribute (room spare total prior : Nat) : List Track → List Nat
  | [] => []
  | t :: ts =>
      size room spare total prior t ::
      distribute (room - t.want) spare total (prior + t.weight) ts

def allocate (available : Nat) (ts : List Track) : Option (List Nat) :=
  if fixed ts ≤ available ∧ Track.star 0 ∉ ts then
    let room := available - fixed ts
    some (distribute room (room - demand ts) (weight ts) 0 ts)
  else none

private theorem count (ts : List Track) (room spare total prior : Nat) :
    (distribute room spare total prior ts).length = ts.length := by
  induction ts generalizing room prior with
  | nil => rfl
  | cons t ts ih => simp [distribute, ih]

/-- Only earlier Auto demands and earlier Star weights affect the size
at a given position once the budgets for the axis have been fixed. -/
private theorem atPosition (before after : List Track) (t : Track)
    (room spare total prior : Nat) :
    (distribute room spare total prior (before ++ t :: after))[before.length]? =
    some (size (room - demand before) spare total (prior + weight before) t) := by
  induction before generalizing room prior with
  | nil => simp [distribute, demand, weight]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, distribute, List.getElem?_cons_succ, ih]
    simp [demand, weight, Nat.sub_sub, Nat.add_assoc]

private theorem balance (ts : List Track) (room spare total prior : Nat) :
    (distribute room spare total prior ts).sum + share spare total prior =
    fixed ts + min room (demand ts) + share spare total (prior + weight ts) := by
  induction ts generalizing room prior with
  | nil => simp [distribute, fixed, demand, weight]
  | cons t ts ih =>
    have step := ih (room - t.want) (prior + t.weight)
    have mono : share spare total prior ≤ share spare total (prior + t.weight) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left spare (Nat.le_add_right _ _))
    cases t <;>
      simp [distribute, size, fixed, demand, weight, Track.fixed, Track.want, Track.weight,
        Nat.add_assoc] at step mono ⊢ <;> omega

/-- A measured span is a half-open interval. Its origin is the first
edge and its extent is the distance to the exclusive end edge. -/
def span (sizes : List Nat) (s : Layout.Span) : Option (Nat × Nat) :=
  if s.first < s.stop ∧ s.stop ≤ sizes.length then
    some (Layout.edge sizes s.first, Layout.edge sizes s.stop - Layout.edge sizes s.first)
  else none

structure Allocation (available : Nat) (ts : List Track) (sizes : List Nat) : Prop where
  count : sizes.length = ts.length
  ordered : ∀ before t after, ts = before ++ t :: after →
    sizes[before.length]? = some (size (available - fixed ts - demand before)
      (available - fixed ts - demand ts) (weight ts) (weight before) t)
  bounded : sizes.sum ≤ available
  conserved : 0 < weight ts → sizes.sum = available
  unused : weight ts = 0 → available - sizes.sum = available - fixed ts - demand ts
  measured : ∀ s, s.valid sizes → ∃ origin extent, span sizes s = some (origin, extent) ∧
    origin = Layout.edge sizes s.first ∧ origin + extent = Layout.edge sizes s.stop ∧
    origin + extent ≤ available

theorem allocation {available : Nat} {ts : List Track} {sizes : List Nat}
    (ok : allocate available ts = some sizes) : Allocation available ts sizes := by
  unfold allocate at ok
  split at ok
  next h =>
    simp only [Option.some.injEq] at ok
    subst sizes
    let room := available - fixed ts
    let spare := room - demand ts
    have sums := balance ts room spare (weight ts) 0
    have spent : (distribute room spare (weight ts) 0 ts).sum =
        fixed ts + min room (demand ts) + (if weight ts = 0 then 0 else spare) := by
      by_cases hz : weight ts = 0
      · simpa [share, hz] using sums
      · simpa [share, hz, Nat.mul_div_cancel spare (Nat.pos_of_ne_zero hz)] using sums
    have bound : (distribute room spare (weight ts) 0 ts).sum ≤ available := by
      dsimp [spare, room] at *
      split at spent <;> omega
    refine ⟨count .., ?_, bound, ?_, ?_, ?_⟩
    · intro before t after eq
      subst ts
      simpa only [Nat.zero_add] using
        atPosition before after t room spare (weight (before ++ t :: after)) 0
    · intro positive
      rw [ite_eq_right (Nat.ne_of_gt positive)] at spent
      dsimp [spare, room] at *
      omega
    · intro hz
      rw [ite_eq_left hz] at spent
      dsimp [spare, room] at *
      omega
    · intro s hs
      obtain ⟨lo, hi⟩ := Layout.span _ s hs
      exact ⟨_, _, ite_eq_left hs, rfl, Nat.add_sub_of_le lo,
        by rw [Nat.add_sub_of_le lo]; exact Nat.le_trans hi bound⟩
  next => contradiction

structure Correct : Prop where
  admission : ∀ w ts, (allocate w ts).isSome = true ↔ fixed ts ≤ w ∧ Track.star 0 ∉ ts
  allocated : ∀ w ts sizes, allocate w ts = some sizes → Allocation w ts sizes
  invalidSpan : ∀ sizes s, span sizes s = none ↔ ¬ s.valid sizes

theorem correct : Correct := by
  refine ⟨?_, fun _ _ _ h => allocation h, ?_⟩
  · intro w ts
    unfold allocate
    split <;> simp_all
  · intro sizes s
    simp [span, Layout.Span.valid]

#guard allocate 19 [.auto 15, .absolute 6, .auto 3, .star 1] == some [13, 6, 0, 0]
#guard allocate 12 [.star 1, .auto 2, .star 1, .star 1] == some [3, 2, 3, 4]
#guard allocate 12 [.absolute 3, .auto 4] == some [3, 4]
#guard allocate 12 [.absolute 13] == none
#guard allocate 12 [.star 0] == none
#guard span [3, 2, 3, 4] ⟨1, 3⟩ == some (3, 5)
#guard span [3, 2, 3, 4] ⟨1, 1⟩ == none

end Core.GridTracks
