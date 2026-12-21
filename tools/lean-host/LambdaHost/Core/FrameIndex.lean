import LambdaHost.Core.FrameLayout
import LambdaHost.Core.Dedup

/- Frames.placeRows pairs 1..n with n rows. The loop in lambda/base
stops when either sequence runs out. Equal lengths ensure no control
is dropped. Den_minus handles both the margins and zero-based indices.
The remaining row computation uses the shared placement theorem. -/
DEFS_OF("../../../../lambda/base", "theta:zip");

namespace Core.Serve.Frames
open Mu Algebra

private def zipTest : V := lam% S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")),
  S(A("COND"), S(A("COMP"), A("null"), N(3)), K(A("F")), K(A("T"))))

private def zipStep : V := lam% S(A("CONS"),
  S(A("COMP"), A("apndr"), S(A("CONS"), N(1), S(A("CONS"), S(A("COMP"), N(1), N(2)),
    S(A("COMP"), N(1), N(3))))),
  S(A("COMP"), A("tl"), N(2)), S(A("COMP"), A("tl"), N(3)))

private theorem zipBody : L.«theta:zip» =
    .q #[.s "COMP", .n 1, .q #[.s "WHILE", zipTest, zipStep],
      lam% S(A("CONS"), K(PHI()), N(1), N(2))] := rfl

variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)

include hd in
private theorem zipLoop : ∀ (ns rows acc : List V), ns.length = rows.length →
    Den defs reg (.q #[.s "WHILE", zipTest, zipStep])
      (.q #[.q acc.toArray, .q ns.toArray, .q rows.toArray]) =
      some (.q #[.q (acc ++ (ns.zipWith (fun n r => V.q #[n, r]) rows)).toArray, .q #[], .q #[]])
  | [], [], acc, _ => by
    rw [W_stop hd.while_ (b := Mu.tv false)]
    · simp
    · simp [zipTest, eIf hd.base, eC hd.base, compL, eN, select, Den_null_v hd, eK hd.base, Mu.tv, isT, Mu.T, Mu.F]
    · rfl
  | n :: ns, r :: rows, acc, h => by
    rw [W_step hd.while_ (b := Mu.tv true)
      (y := .q #[.q (acc ++ [V.q #[n, r]]).toArray, .q ns.toArray, .q rows.toArray])]
    · rw [zipLoop ns rows _ (by simpa using h)]
      simp
    · simp [zipTest, eIf hd.base, eC hd.base, compL, eN, select, Den_null_v hd, eK hd.base, Mu.tv, isT, Mu.T, Mu.F]
    · rfl
    · have hn : ¬ ((ns.length : Int) + 1 < 1) := by omega
      have hr : ¬ ((rows.length : Int) + 1 < 1) := by omega
      simp [zipStep, eC hd.base, eS hd.base, compL, eN, select, Den_tl_v hd, Den_apndr' hd, hn, hr]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

include hd in
private theorem zipEqual (hz : defs["theta:zip"]? = some L.«theta:zip»)
    (ns rows : List V) (h : ns.length = rows.length) :
    Den defs reg (.s "theta:zip") (.q #[.q ns.toArray, .q rows.toArray]) =
      some (.q (ns.zipWith (fun n r => V.q #[n, r]) rows).toArray) := by
  rw [Den_def defs reg hz, zipBody]
  simp [eC hd.base, eS hd.base, eK hd.base, compL, eN, select, zipLoop hd _ _ [] h]

include hd in
private theorem minus (n k : Nat) (hw : k ≤ n) (h : n < 2^63) :
    Den defs reg (.s "-") (.q #[.n n, .n k]) = some (.n (n - k : Nat)) := by
  rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega), Int.ofNat_sub hw]

private def rowObj (r : Row) : Obj := .q [.a r.1, r.2]
private def numbered (rs : List Row) : List Obj :=
  rs.zipIdx.map fun (r,i) => .q [.n (i+1), rowObj r]

include hd in
private theorem enumerate (hz : defs["theta:zip"]? = some L.«theta:zip»)
    (rs : List Row) :
    Den defs reg (.s "theta:zip") (.q #[.q (nums 1 rs.length).toArray, (Obj.q (rs.map rowObj)).toV]) =
      some (Obj.q (numbered rs)).toV := by
  simp only [Obj.toV, toVL_eq]
  rw [zipEqual hd hz _ _ (by simp [nums])]
  congr 3
  apply List.ext_getElem
  · simp [nums, numbered]
  · intro i hi hj
    simp [nums, numbered, List.getElem_zipIdx, Nat.add_comm, Obj.toV, Obj.toVL]

include hd in
private theorem normalize (w i : Nat) (r : Row) (hi : i+1 < 2^63) :
    Den defs reg zeroBased.toV (packed w (i+1) r).toV = some (packed w i r).toV := by
  change Den defs reg
    (.q #[.s "CONS", .n 1, .q #[.s "CONS",
      .q #[.s "COMP", .s "-", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 2], .q #[.s "CONST", .n 1]]],
      .q #[.s "COMP", .n 2, .n 2]]]) (.q #[.n w, .q #[.n (i+1 : Nat), (rowObj r).toV]]) =
      some (.q #[.n w, .q #[.n i, (rowObj r).toV]])
  have hm : Den defs reg (.s "-") (.q #[.n ((i : Int) + 1), .n 1]) = some (.n i) := by
    simpa using minus hd (reg := reg) (i+1) 1 (by omega) hi
  simp [eC hd.base, eS hd.base, eK hd.base, compL, eN, select, hm]

/-- The subform of placeRows before distribution over the rows. -/
private def prepare (p : Layout.Profile) : Form :=
  .pair (.comp (.prim "-") (.pair (.sel 1) (.const (.n (2 * p.inset)))))
    (.comp (.prim "theta:zip") (.pair (.comp (.prim "theta:iota")
      (.comp (.prim "length") (.sel 3))) (.sel 3)))

include hd in
private theorem prepareCorrect (hz : defs["theta:zip"]? = some L.«theta:zip»)
    (p : Layout.Profile) (w : Nat) (path : Obj) (rs : List Row)
    (hw : 2 * p.inset ≤ w) (hw' : w < 2^63) (hr : rs.length < 2^63 - 1) :
    Den defs reg (prepare p).toV (Obj.q [.n w, path, .q (rs.map rowObj)]).toV =
      some (Obj.q [.n (w - 2 * p.inset), .q (numbered rs)]).toV := by
  have hm := minus hd (reg := reg) w (2 * p.inset) hw hw'
  have he := enumerate hd (reg := reg) hz rs
  simp only [Obj.toV, toVL_eq, List.map_map] at he
  simp at hm
  simp [prepare, Form.toV, primV, primName, Obj.toV, toVL_eq,
    eC hd.base, eS hd.base, eK hd.base, compL, eN, select, hm, Den_length_v hd,
    Den_iota hd rs.length hr, he]

include hd in
private theorem runRows (hc : CoreDefs defs) (p : Layout.Profile) (w : Nat) :
    ∀ (xs : List (Row × Nat)) (out : List Obj), (∀ z ∈ xs, z.2+1 < 2^63) →
      xs.mapM (fun (r,i) => evF (placeRow p) (packed w i r)) = some out →
      (xs.map fun (r,i) => (packed w (i+1) r).toV).mapM
        (Den defs reg (.q #[.s "COMP", (placeRow p).toV, zeroBased.toV])) = some (out.map Obj.toV)
  | [], out, _, h => by
    simp at h
    subst out
    rfl
  | (r,i) :: rest, out, bound, h => by
    rw [List.mapM_cons] at h
    cases e : evF (placeRow p) (packed w i r) with
    | none => simp [e] at h
    | some v =>
      cases tail : rest.mapM (fun (r,i) => evF (placeRow p) (packed w i r)) with
      | none => simp [e, tail] at h
      | some vs =>
        simp [e, tail] at h
        subst out
        have hr := runRows hc p w rest vs (fun z hz => bound z (by simp [hz])) tail
        simp only [List.map_cons, List.mapM_cons, Den_comp2 hd.base, normalize hd w i r (bound (r,i) (by simp)),
          Option.bind_some, bridge_pure hc (placeRow p) rfl _ _ e, hr]
        rfl

/-- On the base definitions and within the mu's integer bounds, the placement
form computes exactly the shared flow over the pane's usable width. -/
def IndexCorrect : Prop :=
  ∀ {defs : Defs} (reg : Reg), DedupDefs defs → CoreDefs defs →
    defs["theta:zip"]? = some L.«theta:zip» →
    ∀ (p : Layout.Profile) (w : Nat) (path : Obj) (rs : List Row),
      2 * p.inset ≤ w → w < 2^63 → rs.length < 2^63 - 1 → p.pitch 0 * rs.length < 2^63 →
      Den defs reg (placeRows p).toV (Obj.q [.n w, path, .q (rs.map fun r => .q [.a r.1, r.2])]).toV =
        some (Obj.q ((Layout.flow p (w - 2 * p.inset) (fun _ => 0) 0 rs).map wire)).toV

theorem indexCorrect : IndexCorrect := by
  intro defs reg hd hc hz p w path rs hw hw' hr ht
  let inner := w - 2 * p.inset
  have bound (z : Row × Nat) (h : z ∈ rs.zipIdx) : z.2+1 < 2^63 := by
    obtain ⟨r,i⟩ := z
    have hi := (List.mem_zipIdx h).2.1
    dsimp
    omega
  have rowsDone := runRows hd (reg := reg) hc p inner rs.zipIdx _ bound (placement.sequence p inner rs ht)
  change Den defs reg (.q #[.s "COMP",
      .q #[.s "COMP", .q #[.s "ALPHA", .q #[.s "COMP", (placeRow p).toV, zeroBased.toV]], .s "distl"],
      (prepare p).toV]) (Obj.q [.n w, path, .q (rs.map rowObj)]).toV = _
  rw [Den_comp2 hd.base, prepareCorrect hd hz p w path rs hw hw' hr, Option.bind_some, Den_comp2 hd.base,
    Den_distl hd.toBaseDefs, Option.bind_some]
  simp only [Obj.toV, toVL_eq, eA hd.base, numbered, List.map_map]
  simpa only [List.map_map, Function.comp_def, Option.map_some, packed, rowObj] using
    congrArg (Option.map (fun vs => V.q vs.toArray)) rowsDone

end Core.Serve.Frames
