import LambdaHost.Core.GridArrangement

/-!
A finite specification of the index pass in `kernel.placement`.
Inputs have typed indices (none denotes automatic), before measurement.
Represent heights by their values at column boundaries. Search visits
possible landing edges in order, rather than materializing rows or cells.
The jump lemmas below justify skipping interiors of blockers.
-/
namespace Core.AutoPlacement

def limit : Nat := 2^63 - 1

structure Input where
  key : String
  row : Option Nat := none
  column : Option Nat := none
  height : Nat := 1
  width : Nat := 1
  deriving DecidableEq, Repr

def Input.auto (i : Input) : Bool := i.row.isNone || i.column.isNone

structure Rect where
  top : Nat
  left : Nat
  bottom : Nat
  right : Nat
  deriving DecidableEq, Repr

def overlaps (a b : Rect) : Bool :=
  decide (a.top < b.bottom ∧ b.top < a.bottom ∧ a.left < b.right ∧ b.left < a.right)

def covers (b : Rect) (r c : Nat) : Bool :=
  decide (b.top ≤ r ∧ r < b.bottom ∧ b.left ≤ c ∧ c < b.right)

structure Placed where
  source : Input
  rect : Rect
  deriving DecidableEq, Repr

structure Axes where
  rows : Nat
  columns : Nat
  grow : Bool

def axes (rows columns : Nat) (xs : List Input) : Axes :=
  ⟨max 1 rows, max 1 columns, xs.any Input.auto⟩

def clamp (n i : Nat) := min i (n - 1)

def candidate (columns : Nat) (i : Input) (r c : Nat) : Rect :=
  ⟨r, c, r + i.height, min columns (c + i.width)⟩

def manual (a : Axes) (i : Input) : Rect :=
  let b := candidate a.columns i (clamp a.rows (i.row.getD 0)) (clamp a.columns (i.column.getD 0))
  if a.grow then b else { b with bottom := min a.rows b.bottom }

def reserved (a : Axes) (xs : List Input) : List Rect :=
  (xs.filter (fun x => !x.auto)).map (manual a)

structure State where
  rows : Nat
  occupied : List Rect
  marks : List Nat
  height : Nat → Nat

def initial (a : Axes) (xs : List Input) : State :=
  let edges := xs.flatMap fun i =>
    match i.column with
    | none => []
    | some c =>
      let left := clamp a.columns c
      [left, left + i.width]
  ⟨a.rows, reserved a xs, 0 :: edges.filter (· < a.columns), fun _ => 0⟩

private def sorted (xs : List Nat) := xs.mergeSort
private def higher (n : Nat) (xs : List Nat) := sorted (xs.filter (n < ·))

/-- The first uncovered point is the start or the bottom of a blocker.
A floating manual placement does not fill the gap above it. -/
def rise (used : List Rect) (start c : Nat) : Nat :=
  let levels := start :: higher start (used.map Rect.bottom)
  (levels.find? fun r => !(used.any fun b => covers b r c)).getD start

def commit (a : Axes) (s : State) (b : Rect) (automatic : Bool) : State :=
  let used := b :: s.occupied
  let marks := if b.right < a.columns then b.right :: s.marks else s.marks
  let height := fun c =>
    if b.left ≤ c ∧ c < b.right ∧ (automatic = true ∨ s.height c = b.top)
    then rise used b.bottom c else s.height c
  ⟨max s.rows b.bottom, used, marks, height⟩

/-- A fixed column uses the highest of its covered marks. A free
column probes column zero and the right edges of occupied rectangles.
At a row break visit higher marks, the grid end, then any remaining
reserved bottoms. All of these sets are finite even for very long spans. -/
def candidates (a : Axes) (s : State) (i : Input) : List Rect :=
  let bottoms := s.occupied.map Rect.bottom
  let heights := s.marks.map s.height
  match i.column with
  | some col =>
    let c := clamp a.columns col
    let covered := s.marks.filter (fun j => decide (c ≤ j ∧ j < c + i.width))
    let r := ((covered.map s.height).max?).getD 0
    (r :: higher r bottoms).map (fun y => candidate a.columns i y c)
  | none =>
    let r := match i.row with
      | some row => clamp a.rows row
      | none => heights.min?.getD 0
    let last := max r (heights.max?.getD 0)
    let levels := r :: higher r heights ++ (if last < s.rows then [s.rows] else []) ++
      higher (max last s.rows) bottoms
    let columns := 0 :: sorted ((s.occupied.map Rect.right).filter (· < a.columns))
    levels.flatMap (fun y => columns.map (candidate a.columns i y))

def choose (a : Axes) (s : State) (i : Input) : Option Rect :=
  if i.auto then (candidates a s i).find? (fun b => !(s.occupied.any (overlaps b)))
  else some (manual a i)

def run (a : Axes) (s : State) : List Input → Option (List Placed)
  | [] => some []
  | i :: xs => do
    let b ← choose a s i
    let ys ← run a (commit a s b i.auto) xs
    return ⟨i,b⟩ :: ys

structure Result where
  rows : Nat
  columns : Nat
  children : List Placed
  deriving DecidableEq, Repr

def legal (i : Input) : Bool :=
  decide (0 < i.width ∧ i.width ≤ limit ∧ 0 < i.height ∧ i.height ≤ limit ∧
    i.row.getD 0 ≤ limit ∧ i.column.getD 0 ≤ limit)

def fits (rows columns : Nat) (b : Rect) : Bool :=
  decide (b.top < b.bottom ∧ b.bottom ≤ rows ∧ b.left < b.right ∧ b.right ≤ columns)

def indices (rows columns : Nat) (xs : List Input) : Option Result := do
  if ¬((xs.map Input.key).Nodup ∧ xs.all legal ∧ rows ≤ limit ∧ columns ≤ limit) then none else
    let a := axes rows columns xs
    let ys ← run a (initial a xs) xs
    let count := max a.rows ((ys.map (fun y => y.rect.bottom)).max?.getD 0)
    if count ≤ limit ∧ ys.all (fun y => fits count a.columns y.rect) then
      some ⟨count, a.columns, ys⟩
    else none

/-- Install the resolved spans without changing visibility, alignment,
label kind or margins. -/
def install (p : Placed) (c : GridArrangement.Child) : GridArrangement.Child :=
  { c with key := p.source.key
           horizontal := {c.horizontal with span := ⟨p.rect.left, p.rect.right⟩}
           vertical := {c.vertical with span := ⟨p.rect.top, p.rect.bottom⟩} }

theorem skipRight (columns : Nat) (i : Input) (r c : Nat) (b : Rect)
    (blocked : overlaps (candidate columns i r c) b = true) (j : Nat)
    (lo : c ≤ j) (hi : j < b.right) : overlaps (candidate columns i r j) b = true := by
  unfold overlaps at blocked ⊢
  have hit := of_decide_eq_true blocked
  apply decide_eq_true
  simp only [candidate] at hit ⊢
  omega

theorem skipDown (columns : Nat) (i : Input) (r c : Nat) (b : Rect)
    (blocked : overlaps (candidate columns i r c) b = true) (j : Nat)
    (lo : r ≤ j) (hi : j < b.bottom) : overlaps (candidate columns i j c) b = true := by
  unfold overlaps at blocked ⊢
  have hit := of_decide_eq_true blocked
  apply decide_eq_true
  simp only [candidate] at hit ⊢
  omega

structure Schedule (a : Axes) (s : State) (xs : List Input) (ys : List Placed) : Prop where
  ordered : ys.map Placed.source = xs
  fixed : ∀ p ∈ ys, p.source.auto = false → p.rect = manual a p.source
  avoids : ∀ p ∈ ys, p.source.auto = true → ∀ b ∈ s.occupied, overlaps p.rect b = false
  earlier : ys.Pairwise (fun x y => y.source.auto = true → overlaps y.rect x.rect = false)

private theorem scheduled (a : Axes) (s : State) (xs : List Input) (ys : List Placed)
    (ok : run a s xs = some ys) : Schedule a s xs ys := by
  induction xs generalizing s ys with
  | nil =>
    simp [run] at ok
    subst ys
    exact ⟨rfl, by simp, by simp, by simp⟩
  | cons i xs ih =>
    cases pick : choose a s i with
    | none => simp [run, pick] at ok
    | some b =>
      cases tail : run a (commit a s b i.auto) xs with
      | none => simp [run, pick, tail] at ok
      | some zs =>
        simp [run, pick, tail] at ok
        subst ys
        have rest := ih _ _ tail
        refine ⟨by simp [rest.ordered], ?_, ?_, List.pairwise_cons.mpr ⟨?_, rest.earlier⟩⟩
        · intro p hp manualOnly
          rcases List.mem_cons.mp hp with rfl | h
          · change i.auto = false at manualOnly
            simp [choose, manualOnly] at pick
            exact pick.symm
          · exact rest.fixed p h manualOnly
        · intro p hp autoOnly other mem
          rcases List.mem_cons.mp hp with rfl | h
          · change i.auto = true at autoOnly
            unfold choose at pick
            rw [ite_eq_left autoOnly] at pick
            have clear := List.find?_some pick
            simp at clear
            exact clear other mem
          · exact rest.avoids p h autoOnly other (List.mem_cons_of_mem _ mem)
        · intro p hp automatic
          exact rest.avoids p hp automatic b List.mem_cons_self

structure Resolved (r c : Nat) (xs : List Input) (out : Result) : Prop where
  unique : (xs.map Input.key).Nodup
  positive : xs.all legal = true
  rows : max 1 r ≤ out.rows ∧ out.rows ≤ limit
  columns : out.columns = max 1 c
  bounds : ∀ p ∈ out.children, fits out.rows out.columns p.rect = true
  sequence : Schedule (axes r c xs) (initial (axes r c xs) xs) xs out.children

theorem resolved {r c : Nat} {xs : List Input} {out : Result}
    (ok : indices r c xs = some out) : Resolved r c xs out := by
  unfold indices at ok
  split at ok
  · contradiction
  next h =>
    have accepted := Decidable.of_not_not h
    cases runOK : run (axes r c xs) (initial (axes r c xs) xs) xs with
    | none => simp [runOK] at ok
    | some ys =>
      simp only [runOK, bind, Option.bind] at ok
      split at ok
      next valid =>
        cases ok
        refine ⟨accepted.1, accepted.2.1, ⟨?_, valid.1⟩, rfl, List.all_eq_true.mp valid.2,
          scheduled _ _ _ _ runOK⟩
        exact Nat.le_max_left _ _
      · contradiction

theorem protectedManual {r c : Nat} {xs : List Input} {out : Result}
    (ok : indices r c xs = some out) (p : Placed) (hp : p ∈ out.children) (pa : p.source.auto = true)
    (q : Placed) (hq : q ∈ out.children) (qm : q.source.auto = false) :
    overlaps p.rect q.rect = false := by
  have seq := (resolved ok).sequence
  have src : q.source ∈ xs := seq.ordered ▸ List.mem_map_of_mem hq
  apply seq.avoids p hp pa
  exact List.mem_map.mpr ⟨q.source, List.mem_filter.mpr ⟨src, by simp [qm]⟩, (seq.fixed q hq qm).symm⟩

theorem valid {r c : Nat} {xs : List Input} {out : Result}
    (ok : indices r c xs = some out) (g : GridArrangement.Grid)
    (hr : g.rows.sizes.length = out.rows) (hc : g.columns.sizes.length = out.columns)
    (p : Placed) (hp : p ∈ out.children) (template : GridArrangement.Child) :
    GridArrangement.valid g (install p template) := by
  have b := (resolved ok).bounds p hp
  simp only [fits, decide_eq_true_eq] at b
  simp only [GridArrangement.valid, install, Layout.Span.valid, hr, hc]
  exact ⟨b.2.2, b.1, b.2.1⟩

private theorem overlap_symm (a b : Rect) : overlaps a b = overlaps b a := by
  apply Bool.eq_iff_iff.mpr
  unfold overlaps
  exact ⟨fun h => decide_eq_true (by have := of_decide_eq_true h; omega),
         fun h => decide_eq_true (by have := of_decide_eq_true h; omega)⟩

def separate (p q : Placed) : Prop :=
  p.source.auto = true ∨ q.source.auto = true → overlaps p.rect q.rect = false

theorem noCollision {r c : Nat} {xs : List Input} {out : Result}
    (ok : indices r c xs = some out) : out.children.Pairwise separate := by
  apply (resolved ok).sequence.earlier.imp_of_mem
  intro p q hp hq earlier auto
  cases h : q.source.auto with
  | true => exact (overlap_symm _ _).trans (earlier h)
  | false => exact protectedManual ok p hp (auto.resolve_right (by simp [h])) q hq h

structure Correct : Prop where
  resolves : ∀ r c xs out, indices r c xs = some out → Resolved r c xs out
  distinct : ∀ r c xs out, indices r c xs = some out → out.children.Pairwise separate
  spans : ∀ r c xs out, indices r c xs = some out → ∀ g : GridArrangement.Grid,
    g.rows.sizes.length = out.rows → g.columns.sizes.length = out.columns →
      ∀ p ∈ out.children, ∀ template, GridArrangement.valid g (install p template)
  reservedFirst : ∀ r c xs out, indices r c xs = some out →
    ∀ p ∈ out.children, p.source.auto = true →
      ∀ q ∈ out.children, q.source.auto = false → overlaps p.rect q.rect = false
  jumpRight : ∀ n i r c b, overlaps (candidate n i r c) b = true →
    ∀ j, c ≤ j → j < b.right → overlaps (candidate n i r j) b = true
  jumpDown : ∀ n i r c b, overlaps (candidate n i r c) b = true →
    ∀ j, r ≤ j → j < b.bottom → overlaps (candidate n i j c) b = true

theorem correct : Correct :=
  ⟨fun _ _ _ _ => resolved, fun _ _ _ _ => noCollision, fun _ _ _ _ => valid,
   fun _ _ _ _ => protectedManual, skipRight, skipDown⟩

/-- The same edge cases as the JavaScript grid placement checks. -/
private def sample (r c : Nat) (xs : List Input) :=
  (indices r c xs).map fun out => (out.rows, out.columns, out.children.map Placed.rect)

#guard sample 0 0 [] == some (1, 1, [])
#guard sample 1 2 [{key := "z"}, {key := "b"}, {key := "a"}] ==
  some (2, 2, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨1,0,2,1⟩])
#guard sample 1 1 [⟨"first",some 0,none,1,1⟩, ⟨"manual",some 0,some 0,4,1⟩] ==
  some (5, 1, [⟨4,0,5,1⟩, ⟨0,0,4,1⟩])
#guard sample 2 3 [⟨"decoration",some 0,some 0,8,7⟩, ⟨"editor",some 9,some 9,1,1⟩] ==
  some (2, 3, [⟨0,0,2,3⟩, ⟨1,2,2,3⟩])
#guard sample 2 2 [⟨"first",none,some 0,2,4⟩, ⟨"manual",some 1,some 0,4,2⟩] ==
  some (7, 2, [⟨5,0,7,2⟩, ⟨1,0,5,2⟩])
#guard (sample 1 1 [{key := "a"}, {key := "a"}]).isNone
#guard (sample 1 1 [⟨"tall",some 0,some 0,limit,1⟩, {key := "next"}]).isNone

end Core.AutoPlacement
