import LambdaHost.Core.GridSizing
import LambdaHost.Core.WriteBounds

/-! Time a decoded request and one subsequent presentation. All prices are
inclusive upper bounds in ns for work outside the metered dispatcher.
Measure and paint charges may vary by child. The caller must supply a
bound for the remaining pure layout work at the admitted capacities. -/
namespace Deadline.Uefi.Screen
open Mu Algebra Core GridSizing GridProtocol GridArrangement

structure Price where
  capacity : Nat
  measureNs : Nat
  paintNs : Nat
  arrangeNs : Nat

def allowance (p : Price) (n : Nat) :=
  p.arrangeNs + 2 * n * p.measureNs + n * p.paintNs

private theorem count {p : Plan} {pass : Pass} {rs : List Answer} {g : Grid}
    (h : allocatePass p pass rs = some g) :
    rs.length = (batch p.children pass).length := by
  unfold allocatePass reply at h
  split at h
  · rename_i ok
    simpa using ok.2.length_eq
  · contradiction

/-- A successful grid reply can neither add extra device measurements nor
silently skip a requested measurement. Each final child has one frame. -/
theorem counts {p : Plan} {first last : List Answer} {fs : List Frame}
    (h : layout p first last = some fs) :
    first.length + last.length ≤ 2 * p.children.length ∧ fs.length = p.children.length := by
  have done := completed h
  obtain ⟨g,_,a,b,_⟩ := done.passes
  rw [count a, count b]
  exact ⟨GridSizing.correct.calls p g, by simpa using congrArg List.length done.order⟩

def admit (defs : Defs) (reg : Reg) (board : Board) (limit : Limit)
    (r : Deadline.Uefi.Request) (cost : Price) (n : Nat) : Option Nat := do
  let t ← check defs reg board limit r
  let total := t + allowance cost n
  if n ≤ cost.capacity ∧ total ≤ limit.deadlineNs then some total else none

/-- The application-specific request includes the population snapshot,
caller, fillers and expected reply. This charges the complete dispatch
once, including either a successful edit or its expected rejection. -/
def Sound (reg : Reg) : Prop :=
  ∀ defs board limit r cost (p : Plan) total,
    admit defs reg board limit r cost p.children.length = some total →
    total ≤ limit.deadlineNs ∧ p.children.length ≤ cost.capacity ∧
    ∃ dispatchNs, Completes defs reg board limit r dispatchNs ∧
      ∀ q, Covers board q → ∀ v w a b, Dispatch defs reg q limit r v w a b →
      ∀ first last fs, layout p first last = some fs →
      ∀ (measure : Answer → Nat) (paint : Frame → Nat) (arrange : Nat),
        (∀ x ∈ first ++ last, measure x ≤ cost.measureNs) →
        (∀ x ∈ fs, paint x ≤ cost.paintNs) → arrange ≤ cost.arrangeNs →
        elapsed q a b + (arrange + ((first ++ last).map measure).sum + (fs.map paint).sum) ≤ total

theorem sound (reg : Reg) : Sound reg := by
  intro defs board limit r cost p total ok
  unfold admit at ok
  cases checked : check defs reg board limit r with
  | none => simp [checked] at ok
  | some t =>
    simp only [checked, bind, Option.bind] at ok
    split at ok
    · rename_i fits
      cases ok
      refine ⟨fits.2, fits.1, t, check_sound checked, ?_⟩
      intro q covers v w a b run first last fs placed measure paint arrange hm hp ha
      obtain ⟨nm,np⟩ := counts placed
      refine Nat.add_le_add (dispatch_bound checked covers run)
        (Nat.add_le_add (Nat.add_le_add ha ?_) ?_)
      · apply charges_le
        · simpa using nm
        · intro x hx
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact hm y hy
      · apply charges_le
        · simp [np]
        · intro x hx
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact hp y hy
    · contradiction

end Deadline.Uefi.Screen

