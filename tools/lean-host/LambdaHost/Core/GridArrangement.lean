import LambdaHost.Core.GridTracks

/-!
Measure and arrange children whose grid indices have been resolved.
All coordinates are whole logical units. A host supplies measurements
keyed by child and request. A second allocation can use the resulting
Auto demands before placing the same children. The span checks cover
both grids, including collapsed children.

This is the bounded, nonnegative margin policy. Images supply sizes
after any content transformation. Native measurements, the choice of
instructor and the calculation of replacement demands are inputs.
-/
namespace Core.GridArrangement

inductive Align where | leading | center | trailing | stretch
  deriving DecidableEq

inductive Visibility where | visible | hidden | collapsed
  deriving DecidableEq

structure Slot where
  span : Layout.Span
  leading : Nat
  trailing : Nat
  alignment : Align

structure Child where
  key : String
  horizontal : Slot
  vertical : Slot
  visibility : Visibility
  label : Bool

structure Axis where
  sizes : List Nat
  inset : Nat

structure Grid where
  columns : Axis
  rows : Axis
  autoRow : Nat → Bool

/-- Width and height are the inner budgets after padding. -/
def resolve (left top width height : Nat) (columns rows : List GridTracks.Track) : Option Grid := do
  let xs ← GridTracks.allocate width columns
  let ys ← GridTracks.allocate height rows
  return ⟨⟨xs, left⟩, ⟨ys, top⟩, fun i =>
    match rows[i]? with
    | some (.auto _) => true
    | _ => false⟩

def valid (g : Grid) (c : Child) : Prop :=
  c.horizontal.span.valid g.columns.sizes ∧ c.vertical.span.valid g.rows.sizes

instance (g : Grid) (c : Child) : Decidable (valid g c) := by
  unfold valid Layout.Span.valid
  infer_instance

def origin (axis : Axis) (s : Slot) := axis.inset + Layout.edge axis.sizes s.span.first
def extent (axis : Axis) (s : Slot) :=
  Layout.edge axis.sizes s.span.stop - Layout.edge axis.sizes s.span.first
def available (axis : Axis) (s : Slot) := extent axis s - s.leading - s.trailing

structure Request where
  width : Nat
  height : Option Nat
  deriving DecidableEq, Repr

structure Size where
  width : Nat
  height : Nat
  deriving DecidableEq, Repr

abbrev Measure := String → Request → Size

/-- A wrapped label spanning any Auto row can request more height once
the actual width is known. An absent height means no upper limit. -/
def request (g : Grid) (c : Child) : Request :=
  let s := c.vertical.span
  let wraps := c.label && (List.range' s.first (s.stop - s.first)).any g.autoRow
  ⟨available g.columns c.horizontal, if wraps then none else some (available g.rows c.vertical)⟩

def measure (g : Grid) (m : Measure) (c : Child) : Size :=
  if c.visibility = .collapsed then ⟨0, 0⟩ else m c.key (request g c)

/-- Clamp the measurement before alignment. If the leading margin
alone exceeds the span, the empty interval starts at its far edge. -/
def fit (axis : Axis) (s : Slot) (desired : Nat) : Nat × Nat :=
  let start := origin axis s + min s.leading (extent axis s)
  let room := available axis s
  let n := min desired room
  match s.alignment with
  | .leading => (start, n)
  | .center => (start + (room - n) / 2, n)
  | .trailing => (start + (room - n), n)
  | .stretch => (start, room)

structure Box where
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  deriving DecidableEq, Repr

structure Frame where
  key : String
  box : Box
  paint : Bool
  deriving DecidableEq, Repr

def place (g : Grid) (c : Child) (sz : Size) : Frame :=
  if c.visibility = .collapsed then
    ⟨c.key, ⟨origin g.columns c.horizontal, origin g.rows c.vertical, 0, 0⟩, false⟩
  else
    let x := fit g.columns c.horizontal sz.width
    let y := fit g.rows c.vertical sz.height
    ⟨c.key, ⟨x.1, y.1, x.2, y.2⟩, decide (c.visibility = .visible)⟩

def frame (probe final : Grid) (m : Measure) (c : Child) :=
  place final c (measure probe m c)

/-- A failed check refuses the entire layout. Never drop a bad child. -/
def arrange (probe final : Grid) (m : Measure) (cs : List Child) : Option (List Frame) :=
  if ∀ c ∈ cs, valid probe c ∧ valid final c then
    some (cs.map (frame probe final m))
  else none

private theorem accepted {probe final : Grid} {m : Measure} {cs : List Child} {fs : List Frame}
    (h : arrange probe final m cs = some fs) :
    (∀ c ∈ cs, valid probe c ∧ valid final c) ∧ fs = cs.map (frame probe final m) := by
  unfold arrange at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · contradiction

private theorem fits (axis : Axis) (s : Slot) (n : Nat) :
    origin axis s ≤ (fit axis s n).1 ∧
    (fit axis s n).1 + (fit axis s n).2 ≤ origin axis s + extent axis s := by
  cases h : s.alignment <;> simp only [fit, h, available] <;> omega

def contained (g : Grid) (c : Child) (b : Box) : Prop :=
  origin g.columns c.horizontal ≤ b.x ∧
  b.x + b.width ≤ g.columns.inset + Layout.edge g.columns.sizes c.horizontal.span.stop ∧
  origin g.rows c.vertical ≤ b.y ∧
  b.y + b.height ≤ g.rows.inset + Layout.edge g.rows.sizes c.vertical.span.stop

private theorem within (g : Grid) (c : Child) (sz : Size) (h : valid g c) :
    contained g c (place g c sz).box := by
  have hx := (Layout.span _ _ h.1).1
  have hy := (Layout.span _ _ h.2).1
  have fx := fits g.columns c.horizontal sz.width
  have fy := fits g.rows c.vertical sz.height
  unfold place
  split <;> simp only [contained, origin, extent] at fx fy ⊢ <;> omega

private theorem ordered {g h : Grid} {m : Measure} {cs : List Child} {fs : List Frame}
    (ok : arrange g h m cs = some fs) : fs.map Frame.key = cs.map Child.key := by
  rw [(accepted ok).2, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, frame, place]
  split <;> rfl

/-- Reallocating either axis or changing the measurement service does
not change the sequence of identities, even when an instructor changes
the spans, margins or alignment. -/
theorem reflow {g h g' h' : Grid} {m m' : Measure} {cs ds : List Child} {fs ts : List Frame}
    (before : arrange g h m cs = some fs) (after : arrange g' h' m' ds = some ts)
    (same : cs.map Child.key = ds.map Child.key) :
    fs.map Frame.key = ts.map Frame.key := by
  rw [ordered before, ordered after, same]

/-- For unchanged allocations, changing one child's measurement leaves
the other frames identical, including their order and paint flags. -/
theorem localChange {g h : Grid} {m m' : Measure} {cs : List Child} {fs ts : List Frame}
    (before : arrange g h m cs = some fs) (after : arrange g h m' cs = some ts)
    (key : String) (same : ∀ k r, k ≠ key → m k r = m' k r) :
    fs.filter (fun f => f.key != key) = ts.filter (fun f => f.key != key) := by
  rw [(accepted before).2, (accepted after).2]
  clear before after
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    by_cases he : c.key = key
    · simp only [frame, place]
      split <;> simp [he]
    · have eq : frame g h m c = frame g h m' c := by
        simp only [frame, measure, same _ _ he]
      rw [eq]

private theorem resolved {left top width height : Nat} {columns rows : List GridTracks.Track}
    {g : Grid} (ok : resolve left top width height columns rows = some g) :
    g.columns.inset = left ∧ g.rows.inset = top ∧
    g.columns.sizes.sum ≤ width ∧ g.rows.sizes.sum ≤ height ∧
    ∀ i, g.autoRow i = true ↔ ∃ n, rows[i]? = some (.auto n) := by
  cases hx : GridTracks.allocate width columns <;> cases hy : GridTracks.allocate height rows <;>
    simp [resolve, hx, hy] at ok
  subst g
  refine ⟨rfl, rfl, (GridTracks.allocation hx).bounded, (GridTracks.allocation hy).bounded, ?_⟩
  intro i
  cases h : rows[i]? with
  | none => simp [h]
  | some t => cases t <;> simp [h]

/-- The final grid may differ from the probe grid, for example after
a label wraps onto a second line. The final budget still bounds every
frame, regardless of the reported measurements. -/
theorem bounded {left top width height : Nat} {columns rows : List GridTracks.Track}
    {g h : Grid} {m : Measure} {cs : List Child} {fs : List Frame}
    (allocation : resolve left top width height columns rows = some h)
    (ok : arrange g h m cs = some fs) :
    ∀ f ∈ fs, left ≤ f.box.x ∧ f.box.x + f.box.width ≤ left + width ∧
      top ≤ f.box.y ∧ f.box.y + f.box.height ≤ top + height := by
  obtain ⟨hl, ht, hw, hh, _⟩ := resolved allocation
  obtain ⟨validity, rfl⟩ := accepted ok
  intro f hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  have valid := (validity c hc).2
  have x := (Layout.span _ _ valid.1).2
  have y := (Layout.span _ _ valid.2).2
  have inside : contained h c (frame g h m c).box := within h c _ valid
  unfold contained origin at inside
  omega

structure Correct : Prop where
  autoRows : ∀ l t w h xs ys g, resolve l t w h xs ys = some g →
    ∀ i, g.autoRow i = true ↔ ∃ n, ys[i]? = some (.auto n)
  sampled : ∀ g m c, c.visibility ≠ .collapsed → measure g m c = m c.key (request g c)
  unbounded : ∀ g c, (request g c).height = none ↔ c.label = true ∧
    ∃ i, c.vertical.span.first ≤ i ∧ i < c.vertical.span.stop ∧ g.autoRow i = true
  collapsed : ∀ g h m c, c.visibility = .collapsed →
    measure g m c = ⟨0, 0⟩ ∧ frame g h m c =
      ⟨c.key, ⟨origin h.columns c.horizontal, origin h.rows c.vertical, 0, 0⟩, false⟩
  hidden : ∀ g h m (c : Child), frame g h m {c with visibility := .hidden} =
    {frame g h m {c with visibility := .visible} with paint := false}
  paints : ∀ g h m c, (frame g h m c).paint = true ↔ c.visibility = .visible
  refuse : ∀ g h m cs, arrange g h m cs = none ↔
    ∃ c ∈ cs, ¬valid g c ∨ ¬valid h c
  order : ∀ g h m cs fs, arrange g h m cs = some fs → fs.map Frame.key = cs.map Child.key
  withinSpans : ∀ g h m cs fs, arrange g h m cs = some fs →
    ∀ c ∈ cs, frame g h m c ∈ fs ∧ contained h c (frame g h m c).box
  budget : ∀ l t w height xs ys g h m cs fs, resolve l t w height xs ys = some h →
    arrange g h m cs = some fs →
    ∀ f ∈ fs, l ≤ f.box.x ∧ f.box.x + f.box.width ≤ l + w ∧
      t ≤ f.box.y ∧ f.box.y + f.box.height ≤ t + height
  stable : ∀ g h g' h' m m' cs ds fs ts,
    arrange g h m cs = some fs → arrange g' h' m' ds = some ts →
    cs.map Child.key = ds.map Child.key → fs.map Frame.key = ts.map Frame.key
  unchanged : ∀ g h m m' cs fs ts, arrange g h m cs = some fs → arrange g h m' cs = some ts →
    ∀ key, (∀ k r, k ≠ key → m k r = m' k r) →
    fs.filter (fun f => f.key != key) = ts.filter (fun f => f.key != key)

theorem correct : Correct := by
  constructor
  · exact fun _ _ _ _ _ _ _ h => (resolved h).2.2.2.2
  · exact fun _ _ _ h => ite_eq_right h
  · intro g c
    simp [request, List.any_eq_true]
    intro _
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    apply and_congr_left
    intro _
    omega
  · intro g h m c hc
    simp [frame, measure, place, hc]
  · intro g h m c
    rfl
  · intro g h m c
    cases hv : c.visibility <;> simp [frame, place, hv]
  · intro g h m cs
    simp [arrange]
    apply exists_congr
    intro c
    by_cases h : valid g c <;> simp [h]
  · exact fun _ _ _ _ _ ok => ordered ok
  · intro g h m cs fs ok c hc
    obtain ⟨validity, rfl⟩ := accepted ok
    exact ⟨List.mem_map_of_mem hc, within h c _ (validity c hc).2⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ => bounded
  · exact fun _ _ _ _ _ _ _ _ _ _ => reflow
  · exact fun _ _ _ _ _ _ _ => localChange

/-- One wrapping label, two columns and one Auto row. The indicator
column also carries a collapsed child whose origin stays at its track. -/
private def sample (stop : Nat) : Option (List Frame) := do
  let first ← resolve 4 6 100 60 [.star 1, .absolute 12] [.auto 16, .star 1]
  let final ← resolve 4 6 100 60 [.star 1, .absolute 12] [.auto 31, .star 1]
  let label : Child := ⟨"heading", ⟨⟨0, stop⟩, 4, 3, .center⟩, ⟨⟨0, 1⟩, 1, 2, .stretch⟩, .visible, true⟩
  let hint : Child := ⟨"hint", ⟨⟨1, 2⟩, 2, 1, .trailing⟩, ⟨⟨1, 2⟩, 1, 1, .center⟩, .collapsed, false⟩
  arrange first final (fun _ q => if q = ⟨81, none⟩ then ⟨60, 28⟩ else ⟨0, 0⟩) [label, hint]

#guard sample 1 == some [⟨"heading", ⟨18, 7, 60, 28⟩, true⟩, ⟨"hint", ⟨92, 37, 0, 0⟩, false⟩]
#guard sample 0 == none
#guard sample 3 == none
#guard fit ⟨[10], 2⟩ ⟨⟨0, 1⟩, 20, 2, .leading⟩ 8 == (12, 0)
#guard fit ⟨[10], 2⟩ ⟨⟨0, 1⟩, 1, 2, .trailing⟩ 3 == (7, 3)
#guard fit ⟨[10], 2⟩ ⟨⟨0, 1⟩, 1, 2, .trailing⟩ 70 == (3, 7)

end Core.GridArrangement
