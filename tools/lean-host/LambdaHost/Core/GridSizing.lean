import LambdaHost.Core.GridProtocol
import LambdaHost.Core.AutoPlacement
import LambdaHost.Core.Dedup

/-!
Two measurements of the same resolved grid, following lambda/layout and
MonoView GridExtensions. The design supplies tracks, padding, child slots
and visibility. The target supplies only observations for the requested
constraints. The second pass can replace every first-pass Auto demand.
The numeric policy here is the bounded AREST whole-unit policy.
-/
DEFS_OF("../../../../lambda/layout", "layout:gm_min", "layout:gm_max", "layout:gm_trim", "layout:gm_inside");

namespace Core.GridSizing
open GridArrangement GridTracks GridProtocol

structure AxisPlan where
  outer : Nat
  leading : Nat
  trailing : Nat
  tracks : List Track
  deriving Repr

def AxisPlan.inner (a : AxisPlan) := a.outer - a.leading - a.trailing

/-- Implicit tracks from automatic placement start with no demand. -/
def extend (ts : List Track) (count : Nat) : List Track :=
  ts ++ List.replicate (count - ts.length) (.auto 0)

def AxisPlan.ready (a : AxisPlan) : Bool :=
  decide (a.leading + a.trailing + fixed a.tracks ≤ a.outer ∧ a.outer ≤ AutoPlacement.limit) &&
  a.tracks.all fun t => match t with
    | .auto n => n == 0
    | .star n => 0 < n
    | .absolute _ => true

structure Plan where
  columns : AxisPlan
  rows : AxisPlan
  children : List Child

def Plan.ready (p : Plan) : Prop :=
  p.columns.ready ∧ p.rows.ready ∧ (p.children.map Child.key).Nodup ∧
    ∀ c ∈ p.children, c.horizontal.span.first < c.horizontal.span.stop ∧
      c.horizontal.span.stop ≤ p.columns.tracks.length ∧
      c.vertical.span.first < c.vertical.span.stop ∧ c.vertical.span.stop ≤ p.rows.tracks.length

instance (p : Plan) : Decidable p.ready := by unfold Plan.ready; infer_instance

def slice (ts : List Track) (s : Slot) :=
  (ts.drop s.span.first).take (s.span.stop - s.span.first)

def auto : Track → Bool | .auto _ => true | _ => false
def flexible : Track → Bool | .absolute _ => false | _ => true

/-- Every Absolute track in the span contributes. The entire flexible
pool contributes at most once even if several Star and Auto tracks occur. -/
def cap (a : AxisPlan) (s : Slot) :=
  let ts := slice a.tracks s
  fixed ts + (if ts.any flexible then a.inner - fixed a.tracks else 0)

def inside (n : Nat) (s : Slot) := n - s.leading - s.trailing

def touches (p : Plan) (c : Child) : Bool :=
  (slice p.columns.tracks c.horizontal).any auto ||
  (slice p.rows.tracks c.vertical).any auto

def firstRequest (p : Plan) (c : Child) : Request :=
  ⟨inside (cap p.columns c.horizontal) c.horizontal,
   some (inside (cap p.rows c.vertical) c.vertical)⟩

structure Pass where
  includeChild : Child → Bool
  ask : Child → Request

def desired (p : Plan) : Pass :=
  ⟨fun c => decide (c.visibility ≠ .collapsed) && touches p c, firstRequest p⟩

def finalPass (g : Grid) : Pass :=
  ⟨fun c => decide (c.visibility ≠ .collapsed), request g⟩

def batch (cs : List Child) (pass : Pass) : List Query :=
  (cs.filter pass.includeChild).map (fun c => (c.key, pass.ask c))

/-- A contribution is a measured size with that child's own two margins.
A child spanning more than one track contributes to neither track. -/
structure Dimension where
  slot : Child → Slot
  size : Size → Nat

def horizontal : Dimension := ⟨Child.horizontal, Size.width⟩
def vertical : Dimension := ⟨Child.vertical, Size.height⟩

def contributes (d : Dimension) (pass : Pass) (i : Nat) (c : Child) : Bool :=
  let s := (d.slot c).span
  pass.includeChild c && decide (s.first = i ∧ s.stop = i+1)

def amount (d : Dimension) (pass : Pass) (m : Measure) (c : Child) : Nat :=
  let s := d.slot c
  s.leading + s.trailing + d.size (m c.key (pass.ask c))

def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

def required (d : Dimension) (pass : Pass) (m : Measure) (cs : List Child) (i : Nat) :=
  peak ((cs.filter (contributes d pass i)).map (amount d pass m))

def price (needs : Nat → Nat) (i : Nat) : Track → Track
  | .auto _ => .auto (needs i)
  | t => t

def update (ts : List Track) (needs : Nat → Nat) : List Track :=
  ts.zipIdx.map (fun e => price needs e.2 e.1)

/-- Guard the checked sums of measured demands, weights and the largest
cumulative Star product before calling the shared allocator. -/
def safe (budget : Nat) (ts : List Track) : Prop :=
  weight ts ≤ AutoPlacement.limit ∧
  (budget - fixed ts - demand ts) * weight ts ≤ AutoPlacement.limit ∧
  ∀ t ∈ ts, t.want ≤ AutoPlacement.limit

instance (budget : Nat) (ts : List Track) : Decidable (safe budget ts) := by unfold safe; infer_instance

def sized (p : Plan) (pass : Pass) (m : Measure) : Option Grid :=
  let xs := update p.columns.tracks (required horizontal pass m p.children)
  let ys := update p.rows.tracks (required vertical pass m p.children)
  if safe p.columns.inner xs ∧ safe p.rows.inner ys then
    resolve p.columns.leading p.rows.leading p.columns.inner p.rows.inner xs ys
  else none

def allocatePass (p : Plan) (pass : Pass) (rs : List Answer) : Option Grid :=
  (reply (batch p.children pass) rs).bind (sized p pass)

/-- The final answers determine both the replacement allocation and the
sizes passed to place. The probe only determines the final constraints. -/
def layout (p : Plan) (first last : List Answer) : Option (List Frame) := do
  if ¬p.ready then none else
    let g ← allocatePass p (desired p) first
    let h ← allocatePass p (finalPass g) last
    finish g h p.children last

/-- Optional reuse is scoped to one snapshot whose content and font
are known unchanged. A different constraint always requests a fresh size. -/
def reuse (prior : List Answer) (current : Measure) : Measure :=
  fun k q => match prior.lookup (k,q) with
    | some z => z
    | none => current k q

/-- MonoView also supports signed child margins. These two formulas
give the signed measurement policy, then specialize to AREST's bounded
nonnegative slots. They do not widen the executable input contract. -/
def signedInner (n : Nat) (l r : Int) := ((n : Int) - (l + r)).toNat
def signedOuter (n : Nat) (l r : Int) := ((n : Int) + (l + r)).toNat

private theorem peak_le (xs : List Nat) (n : Nat) :
    peak xs ≤ n ↔ ∀ x ∈ xs, x ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak, Nat.max_le, ih]

theorem demand_le (d : Dimension) (pass : Pass) (m : Measure) (cs : List Child) (i n : Nat) :
    required d pass m cs i ≤ n ↔
    ∀ c ∈ cs, contributes d pass i c = true → amount d pass m c ≤ n := by
  simp [required, peak_le]
  exact ⟨fun h c hc accepts => h _ c hc accepts rfl, fun h _ c hc accepts eq => eq ▸ h c hc accepts⟩

theorem boundedCap (a : AxisPlan) (s : Slot) (h : a.ready = true) : cap a s ≤ a.inner := by
  have splitCost (ts : List Track) (n : Nat) :
      fixed (ts.take n) + fixed (ts.drop n) = fixed ts := by
    simpa only [fixed, List.map_append, List.sum_append] using congrArg fixed (List.take_append_drop n ts)
  have less : fixed (slice a.tracks s) ≤ fixed a.tracks := by
    have left := splitCost a.tracks s.span.first
    have right := splitCost (a.tracks.drop s.span.first) (s.span.stop - s.span.first)
    unfold slice
    omega
  have room : fixed a.tracks ≤ a.inner := by
    simp [AxisPlan.ready] at h
    unfold AxisPlan.inner
    omega
  simp only [cap]
  split <;> omega

theorem reuseStable (prior : List Answer) (current : Measure)
    (agrees : ∀ a ∈ prior, current a.1.1 a.1.2 = a.2) : reuse prior current = current := by
  funext k q
  unfold reuse
  cases e : prior.lookup (k,q) with
  | none => rfl
  | some z =>
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp e
    exact (agrees ((k,q),z) (by rw [eq]; simp)).symm

theorem permute (p : Plan) (first first' last last' : List Answer)
    (h₁ : first.Perm first') (h₂ : last.Perm last') :
    layout p first last = layout p first' last' := by
  have same (pass : Pass) (a b : List Answer) (h : a.Perm b) :
      allocatePass p pass a = allocatePass p pass b := by
    rw [allocatePass, allocatePass, reply_perm _ h]
  simp only [layout, same _ _ _ h₁, same _ _ _ h₂, GridProtocol.correct.sameFrames _ _ _ _ _ h₂]

/- Results of the actual executable forms for margin trimming and
the reduction used by layout:gm_largest on a nonempty list. -/
section lambda
open Mu Algebra
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)

include hd in
private theorem greater (x y : Nat) :
    Den defs reg (.s "gt") (.q #[.n x, .n y]) = some (Mu.tv (decide (y < x))) := by
  simpa using Den_gt_n hd.toBaseDefs (reg := reg) x y

include hd in
theorem trim (h : defs["layout:gm_trim"]? = some L.«layout:gm_trim»)
    (x y : Nat) (bound : x < 2^63) :
    Den defs reg (.s "layout:gm_trim") (.q #[.n x, .n y]) = some (.n (x - y : Nat)) := by
  rw [Den_def defs reg h]
  by_cases lt : y < x
  · have sub := Den_minus hd (reg := reg) x y (by unfold MIN; omega) (by unfold MAX; omega)
    rw [← Int.ofNat_sub (Nat.le_of_lt lt)] at sub
    simp [L.«layout:gm_trim», eIf hd.base, eC hd.base, eS hd.base, compL, eN, select, greater hd,
      lt, Mu.tv, isT, Mu.T, sub]
  · simp [L.«layout:gm_trim», eIf hd.base, eC hd.base, eS hd.base, eK hd.base, compL, eN, select,
      greater hd, lt, Mu.tv, isT, Mu.F, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt lt)]

include hd in
theorem maximum (h : defs["layout:gm_max"]? = some L.«layout:gm_max») (x y : Nat) :
    Den defs reg (.s "layout:gm_max") (.q #[.n x, .n y]) = some (.n (max x y : Nat)) := by
  rw [Den_def defs reg h]
  by_cases lt : y < x
  · simp [L.«layout:gm_max», eIf hd.base, eC hd.base, eS hd.base, compL, eN, select, greater hd,
      lt, Mu.tv, isT, Mu.T, Nat.max_eq_left (Nat.le_of_lt lt)]
  · simp [L.«layout:gm_max», eIf hd.base, eC hd.base, eS hd.base, compL, eN, select, greater hd,
      lt, Mu.tv, isT, Mu.F, Nat.max_eq_right (Nat.le_of_not_gt lt)]

include hd in
theorem reducePeak (h : defs["layout:gm_max"]? = some L.«layout:gm_max») (x : Nat) (xs : List Nat) :
    Den defs reg (form "INSERT" [.s "layout:gm_max"]) (.q ((x :: xs).map (fun n : Nat => V.n n)).toArray) =
      some (.n (peak (x :: xs))) := by
  rw [Den_insert defs reg hd.insert]
  induction xs generalizing x with
  | nil => simp [peak, insL]
  | cons y ys ih =>
    rw [List.map_cons, List.map_cons, insL]
    simp only [List.map_cons] at ih
    rw [ih y, Option.bind_some, maximum hd h x]
    rfl

include hd in
theorem inset (h : defs["layout:gm_trim"]? = some L.«layout:gm_trim»)
    (hi : defs["layout:gm_inside"]? = some L.«layout:gm_inside») (x : Nat) (s : Slot) (align : V)
    (bound : x < 2^63) :
    Den defs reg (.s "layout:gm_inside") (.q #[.n x, .q #[.n s.span.first,
      .n (s.span.stop - s.span.first : Nat), .n s.leading, .n s.trailing, align]]) =
      some (.n (inside x s)) := by
  rw [Den_def defs reg hi]
  have sub := trim hd (reg := reg) h x s.leading bound
  have sub' := trim hd (reg := reg) h (x - s.leading) s.trailing (by omega)
  simp [L.«layout:gm_inside», eC hd.base, eS hd.base, compL, eN, select, sub, sub', inside]

include hd in
theorem minimum (h : defs["layout:gm_min"]? = some L.«layout:gm_min») (x y : Nat) :
    Den defs reg (.s "layout:gm_min") (.q #[.n x, .n y]) = some (.n (min x y : Nat)) := by
  rw [Den_def defs reg h]
  by_cases lt : x < y
  · simp [L.«layout:gm_min», eIf hd.base, eC hd.base, eS hd.base, compL, eN, select, Den_lt_n hd,
      lt, Mu.tv, isT, Mu.T, Nat.min_eq_left (Nat.le_of_lt lt)]
  · simp [L.«layout:gm_min», eIf hd.base, eC hd.base, eS hd.base, compL, eN, select, Den_lt_n hd,
      lt, Mu.tv, isT, Mu.F, Nat.min_eq_right (Nat.le_of_not_gt lt)]

end lambda

private theorem sizedTracks {p : Plan} {pass : Pass} {rs : List Answer} {g : Grid}
    (ok : allocatePass p pass rs = some g) :
    ∃ xs ys, resolve p.columns.leading p.rows.leading p.columns.inner p.rows.inner xs ys = some g := by
  unfold allocatePass at ok
  cases h : reply (batch p.children pass) rs with
  | none => simp [h] at ok
  | some m =>
    simp only [h, Option.bind_some, sized] at ok
    split at ok
    · exact ⟨_, _, ok⟩
    · contradiction

structure Completed (p : Plan) (first last : List Answer) (fs : List Frame) : Prop where
  ready : p.ready
  passes : ∃ g h, allocatePass p (desired p) first = some g ∧
    allocatePass p (finalPass g) last = some h ∧ finish g h p.children last = some fs
  order : fs.map Frame.key = p.children.map Child.key
  fits : ∀ f ∈ fs, p.columns.leading ≤ f.box.x ∧
    f.box.x + f.box.width + p.columns.trailing ≤ p.columns.outer ∧
    p.rows.leading ≤ f.box.y ∧ f.box.y + f.box.height + p.rows.trailing ≤ p.rows.outer

theorem completed {p : Plan} {first last : List Answer} {fs : List Frame}
    (ok : layout p first last = some fs) : Completed p first last fs := by
  unfold layout at ok
  split at ok
  · contradiction
  next ready =>
    have good := Decidable.of_not_not ready
    cases probe : allocatePass p (desired p) first with
    | none => simp [probe] at ok
    | some g =>
      cases final : allocatePass p (finalPass g) last with
      | none => simp [probe, final] at ok
      | some h =>
        simp [probe, final] at ok
        obtain ⟨xs, ys, alloc⟩ := sizedTracks final
        have placed := (checked.mp ok).2.2
        refine ⟨good, ⟨g,h,probe,final,ok⟩, GridArrangement.correct.order _ _ _ _ _ placed, ?_⟩
        intro f hf
        have within := bounded alloc placed f hf
        have cx := good.1
        have cy := good.2.1
        simp [AxisPlan.ready] at cx cy
        unfold AxisPlan.inner at within
        omega

theorem sufficient (d : Dimension) (pass : Pass) (m : Measure) (cs : List Child)
    (i : Nat) (c : Child) (hc : c ∈ cs) (one : contributes d pass i c = true) :
    amount d pass m c ≤ required d pass m cs i :=
  (demand_le d pass m cs i _).mp (Nat.le_refl _) c hc one

theorem onePassBudget (pass : Pass) (cs : List Child) : (batch cs pass).length ≤ cs.length := by
  simp [batch, List.length_filter_le]

theorem noDoubleCharge (d : Dimension) (pass : Pass) (m : Measure) (cs : List Child)
    (i : Nat) (c : Child) (many : (d.slot c).span.stop ≠ (d.slot c).span.first + 1) :
    required d pass m (c :: cs) i = required d pass m cs i := by
  have skip : contributes d pass i c = false := by
    simp [contributes]
    intro _ eq
    rw [← eq]
    exact many
  simp [required, skip]

theorem updateAt (ts : List Track) (needs : Nat → Nat) (i : Nat) (t : Track)
    (atIndex : ts[i]? = some t) : (update ts needs)[i]? = some (price needs i t) := by
  simp [update, atIndex, List.getElem?_zipIdx]

theorem reused (prior : List Answer) (current : Measure)
    (valid : ∀ a ∈ prior, current a.1.1 a.1.2 = a.2) (p : Plan) (g : Grid) :
    layout p prior (answer (questions g p.children) (reuse prior current)) =
      layout p prior (answer (questions g p.children) current) := by
  rw [reuseStable prior current valid]

/-- Agreement with the scalar forms consumed by the grid evaluator.
The table hypotheses identify the exact DEFs in lambda/layout. -/
def LambdaAgreement : Prop :=
  ∀ {defs : Mu.Defs} (reg : Algebra.Reg), DedupDefs defs →
    defs["layout:gm_min"]? = some L.«layout:gm_min» → defs["layout:gm_max"]? = some L.«layout:gm_max» →
    defs["layout:gm_trim"]? = some L.«layout:gm_trim» → defs["layout:gm_inside"]? = some L.«layout:gm_inside» →
    (∀ x y : Nat, Algebra.Den defs reg (.s "layout:gm_min") (.q #[.n x, .n y]) = some (.n (min x y : Nat))) ∧
    (∀ (x : Nat) (xs : List Nat),
      Algebra.Den defs reg (Algebra.form "INSERT" [.s "layout:gm_max"])
        (.q ((x :: xs).map (fun n : Nat => V.n n)).toArray) = some (.n (peak (x :: xs)))) ∧
    (∀ (x : Nat) (s : Slot) (align : V), x < 2^63 →
      Algebra.Den defs reg (.s "layout:gm_inside") (.q #[.n x, .q #[.n s.span.first,
        .n (s.span.stop - s.span.first : Nat), .n s.leading, .n s.trailing, align]]) =
        some (.n (inside x s)))

/-- A slot design is attached by its original input. Sizing can extend
rows only after the placement result passes the capacity check. -/
def prepare (x y : AxisPlan) (capacity : Nat) (items : List AutoPlacement.Input)
    (template : AutoPlacement.Input → Child) : Option Plan := do
  let out ← AutoPlacement.indices y.tracks.length x.tracks.length items
  if out.rows ≤ capacity then
    return ⟨{x with tracks := extend x.tracks out.columns}, {y with tracks := extend y.tracks out.rows},
      out.children.map (fun p => AutoPlacement.install p (template p.source))⟩
  else none

theorem prepared {x y : AxisPlan} {capacity : Nat} {items : List AutoPlacement.Input}
    {template : AutoPlacement.Input → Child} {p : Plan}
    (result : prepare x y capacity items template = some p) :
    p.children.map Child.key = items.map AutoPlacement.Input.key ∧
    p.columns.tracks.length = max 1 x.tracks.length ∧
    max 1 y.tracks.length ≤ p.rows.tracks.length ∧ p.rows.tracks.length ≤ capacity := by
  cases idx : AutoPlacement.indices y.tracks.length x.tracks.length items with
  | none => simp [prepare, idx] at result
  | some out =>
    have ok := AutoPlacement.resolved idx
    by_cases fits : out.rows ≤ capacity
    · simp [prepare, idx, fits] at result
      subst p
      constructor
      · simpa [List.map_map, Function.comp_def, AutoPlacement.install] using
          congrArg (List.map AutoPlacement.Input.key) ok.sequence.ordered
      · have := ok.rows.1
        simp [extend, ok.columns]
        omega
    · simp [prepare, idx, fits] at result

structure Correct : Prop where
  protocol : GridProtocol.Correct
  indices : AutoPlacement.Correct
  preparation : ∀ x y capacity items template p, prepare x y capacity items template = some p →
    p.children.map Child.key = items.map AutoPlacement.Input.key ∧
    p.columns.tracks.length = max 1 x.tracks.length ∧
    max 1 y.tracks.length ≤ p.rows.tracks.length ∧ p.rows.tracks.length ≤ capacity
  sampling : ∀ p q, q ∈ batch p.children (desired p) ↔
    ∃ c ∈ p.children, c.visibility ≠ .collapsed ∧ touches p c = true ∧
      (c.key, firstRequest p c) = q
  capBound : ∀ a s, a.ready = true → cap a s ≤ a.inner
  minimumDemand : ∀ d pass m cs i n, required d pass m cs i ≤ n ↔
    ∀ c ∈ cs, contributes d pass i c = true → amount d pass m c ≤ n
  accommodates : ∀ d pass m cs i c, c ∈ cs → contributes d pass i c = true →
    amount d pass m c ≤ required d pass m cs i
  spanning : ∀ d pass m cs i c, (d.slot c).span.stop ≠ (d.slot c).span.first + 1 →
    required d pass m (c :: cs) i = required d pass m cs i
  allocation : ∀ ts needs i t, ts[i]? = some t →
    (update ts needs)[i]? = some (price needs i t)
  measurable : ∀ p first last fs, layout p first last = some fs → Completed p first last fs
  reordered : ∀ p (xs ys zs ws : List Answer), xs.Perm ys → zs.Perm ws → layout p xs zs = layout p ys ws
  reuseSafe : ∀ (prior : List Answer) (current : Measure),
    (∀ a ∈ prior, current a.1.1 a.1.2 = a.2) → ∀ p g,
      layout p prior (answer (questions g p.children) (reuse prior current)) =
        layout p prior (answer (questions g p.children) current)
  misses : ∀ (prior : List Answer) (current : Measure) k q, prior.lookup (k,q) = none →
    reuse prior current k q = current k q
  calls : ∀ p g, (batch p.children (desired p)).length +
    (questions g p.children).length ≤ 2 * p.children.length
  signed : ∀ n s, signedInner n s.leading s.trailing = inside n s ∧
    signedOuter n s.leading s.trailing = s.leading + s.trailing + n
  executable : LambdaAgreement

theorem correct : Correct := by
  refine ⟨GridProtocol.correct, AutoPlacement.correct, fun _ _ _ _ _ _ => prepared, ?_,
    boundedCap, demand_le, sufficient, noDoubleCharge, updateAt, fun _ _ _ _ => completed,
    permute, reused, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp [batch, desired, and_assoc]
  · intro rs m k q missing
    simp [reuse, missing]
  · intro p g
    have one := onePassBudget (desired p) p.children
    have two : (questions g p.children).length ≤ p.children.length :=
      onePassBudget (finalPass g) p.children
    omega
  · intro n s
    unfold signedInner signedOuter inside
    omega
  · intro defs reg hd hmin hmax ht hi
    exact ⟨minimum hd hmin, reducePeak hd hmax, inset hd ht hi⟩

/-- The wrapped heading and collapsed hint of grid-measure.test.js,
starting with automatic unmeasured tracks. -/
private def demo : Plan :=
  ⟨⟨104,4,0,[.star 1,.absolute 12]⟩, ⟨66,6,0,[.auto 0,.star 1]⟩, [
    ⟨"heading", ⟨⟨0,1⟩,4,3,.center⟩, ⟨⟨0,1⟩,1,2,.stretch⟩, .visible, true⟩,
    ⟨"hint", ⟨⟨1,2⟩,2,1,.trailing⟩, ⟨⟨1,2⟩,1,1,.center⟩, .collapsed, false⟩]⟩

private def initialReply : List Answer := [(("heading",⟨81,some 57⟩),⟨80,13⟩)]
private def finalReply : List Answer := [(("heading",⟨81,none⟩),⟨60,28⟩)]

#guard batch demo.children (desired demo) == [("heading",⟨81,some 57⟩)]
#guard layout demo initialReply finalReply ==
  some [⟨"heading",⟨18,7,60,28⟩,true⟩, ⟨"hint",⟨92,37,0,0⟩,false⟩]
#guard (layout demo initialReply initialReply).isNone
#guard (layout demo [] finalReply).isNone
#guard signedOuter 24 (-8) 0 == 16
#guard signedInner 24 (-8) 0 == 32

end Core.GridSizing
