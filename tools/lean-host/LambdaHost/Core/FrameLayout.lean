import LambdaHost.Core.Frames
import LambdaHost.Core.GridProtocol

/-! Placement in the actual frame program after the ordinal and margins
have been normalized. Neither the kind nor any member can depend on
the position. Arithmetic in a form is checked at the mu's 63-bit bound. -/
namespace Core.Serve.Frames
open Layout

abbrev Row := String × Obj

def packed (w i : Nat) (r : Row) : Obj := .q [.n w, .q [.n i, .q [.a r.1, r.2]]]

def wire (r : Placed Row) : Obj :=
  .q [.a r.item.1, .n r.x, .n r.y, .n r.width, .n r.height, r.item.2]

private theorem mul (a b : Nat) (h : a*b < 2^63) :
    prim "*" (.q [.n a, .n b]) = some (.n (a*b)) := by simp [prim, h]

private theorem add (a b : Nat) (h : a+b < 2^63) :
    prim "+" (.q [.n a, .n b]) = some (.n (a+b)) := by simp [prim, h]

theorem one (p : Profile) (w i : Nat) (r : Row)
    (h : p.gap / 2 + p.pitch 0 * i < 2^63) :
    evF (placeRow p) (packed w i r) =
      some (wire ⟨r,p.inset,p.pitch 0 * i + p.gap / 2,w,p.height 0⟩) := by
  let input := packed w i r
  let top := Form.comp (.prim "+") (.pair (.const (.n (p.gap / 2)))
      (.comp (.prim "*") (.pair (.const (.n (p.pitch 0))) (.comp (.sel 1) (.sel 2)))))
  have ht : evF top input =
      some (.n (p.pitch 0 * i + p.gap / 2)) := by
    have hi : evF (.comp (.sel 1) (.sel 2)) input = some (.n i) := rfl
    simp only [top, evF_comp, evF_pair, evF_const, Option.bind_some] at hi ⊢
    rw [hi, Option.bind_some, Option.bind_some, evF_prim, mul (p.pitch 0) i (by omega),
      Option.bind_some, Option.bind_some, evF_prim, add _ _ h, Nat.add_comm]
  change evF (listF [_, _, top, _, _, _]) input = _
  rw [evF_listF]
  simp only [List.mapM_cons, ht, List.mapM_nil]
  rfl

theorem rows (p : Profile) (w i : Nat) (rs : List Row)
    (h : p.pitch 0 * (i + rs.length) < 2^63) :
    (rs.zipIdx i).mapM (fun (r,j) => evF (placeRow p) (packed w j r)) =
      some ((flow p w (fun _ => 0) (p.pitch 0 * i) rs).map wire) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, Nat.add_left_comm i rs.length, Nat.mul_add] at h
    have hi : p.pitch 0 * (i+1+rs.length) < 2^63 := by
      rw [Nat.add_comm (i+1), Nat.mul_add]; exact h
    have ht : p.gap / 2 + p.pitch 0 * i < 2^63 := by
      rw [Nat.mul_add, Nat.mul_one] at h
      have : p.gap ≤ p.pitch 0 := Nat.le_add_left _ _
      omega
    rw [List.zipIdx_cons, flow, List.map_cons, List.mapM_cons]
    simp only [one p w i r ht, ih (i+1) hi, Nat.mul_succ]
    rfl

theorem height (p : Profile) (rs : List Row) (h : p.pitch 0 * rs.length < 2^63) :
    evF (contentHeight p) (.q (rs.map fun r => .q [.a r.1, r.2])) =
      some (.n (extent p (fun _ => 0) rs)) := by
  change prim "*" (.q [.n (p.pitch 0), .n (rs.map (fun r => Obj.q [.a r.1, r.2])).length]) = _
  rw [List.length_map, mul _ _ h]
  simp [extent, List.map_const', Nat.mul_comm]

namespace Strip

/-- A size is observed at the current inner width. A new row starts after
the final height of the preceding one, preserving each control and its
members even when two rows have the same kind. -/
def stack (p : Profile) (width : Nat) (observe : Row → GridArrangement.Size) (start : Nat) :
    List Row → List (Placed Row)
  | [] => []
  | r :: rs =>
    let b := geometry p width start (observe r)
    ⟨r, b.x, b.y, b.width, b.height⟩ :: stack p width observe (start + (b.height + p.gap)) rs

theorem asFlow (p : Profile) (width : Nat) (observe : Row → GridArrangement.Size)
    (start : Nat) (rs : List Row) :
    stack p width observe start rs =
      flow p width (fun r => (observe r).height) start rs := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [stack, flow, ih]
    change ⟨r, p.inset, p.gap / 2 + start, width, p.height (observe r).height⟩ ::
      flow p width (fun r => (observe r).height) (start + p.pitch (observe r).height) rs = _
    rw [Nat.add_comm (p.gap / 2) start]

/-- The wrapping cell asks the shared measurement protocol for its
height at the viewport's inner width. The profile minimum is a lower
bound for the allocation, never an upper bound on that measurement. -/
theorem measured (p : Profile) (w start : Nat) (key : String)
    (size : GridArrangement.Size) :
    let probe := grid p w start 0
    let final := grid p w start size.height
    let q : GridProtocol.Query := (key, ⟨w,none⟩)
    GridProtocol.questions probe [cell key] = [q] ∧
    GridProtocol.finish probe final [cell key] [(q,size)] =
      some [⟨key, geometry p w start size, true⟩] := by
  intro probe final q
  refine ⟨rfl, ?_⟩
  rw [GridProtocol.callback probe final [cell key] (fun _ _ => size) _ (by simp) (by exact List.Perm.refl _)]
  have ok : ∀ c ∈ [cell key], GridArrangement.valid probe c ∧ GridArrangement.valid final c := by
    simp [GridArrangement.valid, Span.valid, probe, final, grid, cell]
  rw [GridArrangement.arrange, ite_eq_left ok]
  rfl

/-- Reflow of the visible minimum rectangles at a different viewport.
Keep the margins, raise each height to the measured demand, and add
only the preceding excess to a row's original top. -/
def reflow (original viewport : Nat) (observe : Row → GridArrangement.Size) (extra : Nat) :
    List (Placed Row) → List (Placed Row)
  | [] => []
  | r :: rs =>
    let height := max r.height (observe r.item).height
    {r with width := r.width + viewport - original, y := r.y + extra, height} ::
      reflow original viewport observe (extra + (height - r.height)) rs

theorem reflow_eq (p : Profile) (original viewport : Nat)
    (observe : Row → GridArrangement.Size) (start extra : Nat) (rs : List Row)
    (hw : 2 * p.inset ≤ original) :
    reflow original viewport observe extra (flow p (original - 2 * p.inset) (fun _ => 0) start rs) =
      stack p (viewport - 2 * p.inset) observe (start + extra) rs := by
  rw [asFlow]
  induction rs generalizing start extra with
  | nil => rfl
  | cons r rs ih =>
    rw [flow, reflow, flow, ih]
    simp only [Profile.pitch, Profile.height, Nat.max_zero]
    congr 2 <;> omega

structure Connection : Prop where
  query : ∀ p w start key (size : GridArrangement.Size),
    let probe := grid p w start 0
    let q : GridProtocol.Query := (key, ⟨w,none⟩)
    GridProtocol.questions probe [cell key] = [q] ∧
    GridProtocol.finish probe (grid p w start size.height) [cell key] [(q,size)] =
      some [⟨key, geometry p w start size, true⟩]
  emitted : ∀ (p : Profile) w rs, p.pitch 0 * List.length rs < 2^63 →
    (rs.zipIdx).mapM (fun (r,j) => evF (placeRow p) (packed w j r)) =
      some ((stack p w (fun _ => ⟨0,0⟩) 0 rs).map wire)
  observed : ∀ p w observe start rs, stack p w observe start rs =
    flow p w (fun r => (observe r).height) start rs
  resized : ∀ (p : Profile) original viewport observe start extra rs, 2 * p.inset ≤ original →
    reflow original viewport observe extra (flow p (original - 2 * p.inset) (fun _ => 0) start rs) =
      stack p (viewport - 2 * p.inset) observe (start + extra) rs
  fits : ∀ (p : Profile) (width : Nat) observe rs, 2 * p.inset + p.hit ≤ width →
    let inner := width - 2 * p.inset
    let m := fun r : Row => GridArrangement.Size.height (observe r)
    let placed := stack p inner observe 0 rs
    placed.map Placed.item = rs ∧ Layout.Fits p inner 0 (extent p m rs) m placed

theorem connection : Connection where
  query := measured
  emitted p w rs h := by
    rw [asFlow]
    simpa using rows p w 0 rs (by simpa using h)
  observed := asFlow
  resized := reflow_eq
  fits p width observe rs hw := by
    intro inner m placed
    unfold placed
    rw [asFlow]
    exact ⟨Layout.recover .., by simpa using (Layout.fits p inner m 0 rs (by unfold inner; omega)).1⟩

end Strip

structure Placement : Prop where
  grid : Strip.Connection
  sequence : ∀ p w rs, Profile.pitch p 0 * List.length rs < 2^63 →
    (rs.zipIdx).mapM (fun (r,j) => evF (placeRow p) (packed w j r)) =
      some ((flow p w (fun _ => 0) 0 rs).map wire)
  total : ∀ p (rs : List Row), Profile.pitch p 0 * rs.length < 2^63 →
    evF (contentHeight p) (.q (rs.map fun r => .q [.a r.1, r.2])) =
      some (.n (extent p (fun _ => 0) rs))
  served : ∀ (w : Nat) (rs : List Row), 2 * listProfile.inset + listProfile.hit ≤ w →
    let inner := w - 2 * listProfile.inset
    let m := fun _ : Row => 0
    Layout.Fits listProfile inner 0 (extent listProfile m rs) m (flow listProfile inner m 0 rs)

theorem placement : Placement where
  grid := Strip.connection
  sequence p w rs h := by simpa using rows p w 0 rs (by simpa using h)
  total := height
  served w rs hw := by simpa using (Layout.fits listProfile (w - 2 * listProfile.inset)
    (fun _ : Row => 0) 0 rs (by omega)).1

end Core.Serve.Frames
