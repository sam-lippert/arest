import LambdaHost.Core.SortCost
/-
WHAT CUTTING A SORTED LIST INTO ITS RUNS ANSWERS AND TAKES IN STEPS OF THE MU. rmap:runs cuts a list where a member's
first is not the next one's: it marks where a run starts (rmap:rv_flags), reads the starts' places (rmap:rv_starts) and
takes the members from each start to the one before the next (rmap:rv_cut, rmap:rv_run). Core.DedupRuns proves what each
answers by places; read so, the runs are the list cut from its first member on (DS.runsL, cut_runs), which is what
theta:keyed keeps under each text. Over n members, with L the binary digits of n:

  rmap:rv_flags                 31 + 5n                         (k_rv_flags)
  rmap:rv_starts                at most 89 + 32n + 106L         (k_rv_starts)
  rmap:rv_cut                   at most 59 + 223n               (k_rv_cut)
  rmap:runs                     at most 165 + 255n + 106L       (k_runs)
-/
namespace Core
open Mu Algebra

/-! ## The runs, by place and from the first member on -/

section places
variable (key : V → V)

/-- Whether two members have one key. -/
def sameK (a b : V) : Bool := veq (key a) (key b)

/-- The members from one place to another, both counted from 0. -/
def runAt (S : List V) (p : Nat × Nat) : List V := (List.range (p.2 - p.1 + 1)).map fun j => S.getD (p.1 + j) dV

/-- The places a run starts at after the first, each less one. -/
def cutsOf (S : List V) (m : Nat) : List Nat := (List.range m).filter (fdK key S)

theorem cutsOf_cons (x y : V) (r : List V) : cutsOf key (x :: y :: r) (r.length + 1) =
    (if sameK key x y then [] else [0]) ++ (cutsOf key (y :: r) r.length).map (· + 1) := by
  rw [cutsOf, filter_range_succ]
  have h0 : fdK key (x :: y :: r) 0 = !sameK key x y := by simp [fdK, sameK]
  have h1 : (fun i => fdK key (x :: y :: r) (i + 1)) = fdK key (y :: r) := by
    funext i; simp [fdK]
  rw [h0, h1, cutsOf]
  cases sameK key x y <;> rfl

theorem runAt_succ (x : V) (S : List V) (p : Nat × Nat) : runAt (x :: S) (p.1 + 1, p.2 + 1) = runAt S p := by
  simp only [runAt, Nat.add_sub_add_right]
  refine List.map_congr_left fun j _ => ?_
  rw [show p.1 + 1 + j = p.1 + j + 1 by omega, List.getD_cons_succ]

theorem runAt_zero (x : V) (S : List V) (e : Nat) : runAt (x :: S) (0, e + 1) = x :: runAt S (0, e) := by
  simp only [runAt, Nat.sub_zero]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.getD_cons_zero, Nat.add_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun j _ => ?_
  simp

/-- The members from each start to the member before the next start are the list's runs. -/
theorem cut_runs : ∀ (S : List V) (m : Nat), S.length = m + 1 →
    ((0 :: (cutsOf key S m).map (· + 1)).zip (cutsOf key S m ++ [m])).map (runAt S) = DS.runsL (sameK key) S
  | [], _, h => by simp at h
  | [x], m, h => by
    have : m = 0 := by simpa using h.symm
    subst this
    simp [cutsOf, runAt, DS.runsL]
  | x :: y :: r, m, h => by
    have hm : m = r.length + 1 := by simp at h; omega
    subst hm
    have ih := cut_runs (y :: r) r.length (by simp)
    rw [cutsOf_cons, DS.runsL, ← ih]
    generalize cutsOf key (y :: r) r.length = F
    have hz : ∀ A B : List Nat, ((A.map (· + 1)).zip (B.map (· + 1))).map (runAt (x :: y :: r)) =
        (A.zip B).map (runAt (y :: r)) := by
      intro A B
      rw [List.zip_map, List.map_map]
      exact List.map_congr_left fun p _ => runAt_succ x (y :: r) p
    by_cases hs : sameK key x y = true
    · simp only [hs, ite_true, List.nil_append]
      obtain ⟨e, E, hE⟩ : ∃ e E, F ++ [r.length] = e :: E := by
        cases F <;> exact ⟨_, _, rfl⟩
      have hE' : F.map (· + 1) ++ [r.length + 1] = (e + 1) :: E.map (· + 1) := by
        rw [show F.map (· + 1) ++ [r.length + 1] = (F ++ [r.length]).map (· + 1) by simp, hE]; rfl
      rw [hE, hE', List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons, hz, runAt_zero]
      rfl
    · simp only [hs, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, List.map_cons]
      rw [show F.map (· + 1) ++ [r.length + 1] = (F ++ [r.length]).map (· + 1) by simp, List.zip_cons_cons,
        List.map_cons]
      have := hz (0 :: F.map (· + 1)) (F ++ [r.length])
      rw [List.map_cons] at this
      rw [this]
      rfl

/-- Where every member's key is not the next one's, each member is a run. -/
theorem runs_single : ∀ S : List V, (∀ i, i + 1 < S.length → fdK key S i = true) →
    DS.runsL (sameK key) S = S.map fun x => [x]
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: r, h => by
    have h0 : sameK key x y = false := by
      have := h 0 (by simp)
      simpa [fdK, sameK] using this
    rw [DS.runsL, h0, runs_single (y :: r) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [fdK] using this]
    rfl

theorem runsL_ne {β : Type} (same : β → β → Bool) : ∀ (S : List β) (r : List β), r ∈ DS.runsL same S →
    r ≠ [] ∧ ∀ z ∈ r, z ∈ S
  | [], r, h => by simp [DS.runsL] at h
  | [x], r, h => by simp [DS.runsL] at h; subst h; simp
  | x :: y :: l, r, h => by
    have ih := runsL_ne same (y :: l)
    rw [DS.runsL] at h
    split at h
    · cases hR : DS.runsL same (y :: l) with
      | nil => rw [hR] at h; simp [DS.consR] at h; subst h; simp
      | cons r' rs =>
        rw [hR] at h ih
        simp only [DS.consR, List.mem_cons] at h
        rcases h with rfl | h
        · refine ⟨by simp, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · simp
          · exact List.mem_cons_of_mem _ ((ih r' (by simp)).2 z hz)
        · exact ⟨(ih r (by simp [h])).1, fun z hz => List.mem_cons_of_mem _ ((ih r (by simp [h])).2 z hz)⟩
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact ⟨(ih r h).1, fun z hz => List.mem_cons_of_mem _ ((ih r h).2 z hz)⟩

theorem runsL_length {β : Type} (same : β → β → Bool) : ∀ S : List β, (DS.runsL same S).length ≤ S.length
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | x :: y :: l => by
    have ih := runsL_length same (y :: l)
    rw [DS.runsL]
    split
    · cases hR : DS.runsL same (y :: l) with
      | nil => simp [DS.consR]
      | cons r' rs => rw [hR] at ih; simp only [DS.consR, List.length_cons] at ih ⊢; omega
    · simp only [List.length_cons] at ih ⊢; omega

theorem runsL_flatten {β : Type} (same : β → β → Bool) : ∀ S : List β, (DS.runsL same S).flatten = S
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have ih := runsL_flatten same (y :: l)
    rw [DS.runsL]
    split
    · cases hR : DS.runsL same (y :: l) with
      | nil => rw [hR] at ih; simp at ih
      | cons r' rs => rw [hR] at ih; simp only [DS.consR, List.flatten_cons, List.cons_append] at ih ⊢; rw [ih]
    · simp only [List.flatten_cons, List.singleton_append, ih]

end places

/-! ## The steps -/

/-- The most steps theta:iota takes at n (k_iota). -/
def iotaK (n : Nat) : Nat := 23 + n + 106 * bits n

section runs
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (key : V → V)
include hd

theorem k_trans2 (a b : List V) (h : a.length = b.length) :
    DenK defs reg (.s "trans") (.q #[.q a.toArray, .q b.toArray]) =
      some (.q ((a.zip b).map fun p => V.q #[p.1, p.2]).toArray, 1) := by
  rw [kP hd.trans (by decide), Den_trans2 hd a b h]; rfl

theorem k_tlr (x : V) (l : List V) :
    DenK defs reg (.s "tlr") (.q (x :: l).toArray) = some (.q (x :: l).dropLast.toArray, 1) := by
  rw [kP hd.tlr (by decide), Den_tlr_v hd]; rfl

theorem k_1r (x : V) (l : List V) :
    DenK defs reg (.s "1r") (.q (x :: l).toArray) = some ((x :: l).getLast (by simp), 1) := by
  rw [kP hd.r1 (by decide), Den_1r hd]; rfl

theorem k_rv_flags (S : List V) (hne : S ≠ [])
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    DenK defs reg (.s "rmap:rv_flags") (.q S.toArray) =
      some (.q ((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).toArray,
        31 + 5 * S.length) := by
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  have one : ∀ y ∈ x :: r, DenK defs reg (.n 1) y = some (key y, 1) := fun y hy => kSel (by rw [eN]; exact hk y hy)
  have hx := one x (List.mem_cons_self ..)
  have hm := seqK_const (DenK defs reg (.n 1)) key 1 r fun y hy => one y (List.mem_cons_of_mem _ hy)
  have hz : (key x :: r.map key).dropLast.length = (r.map key).length := by simp
  have hm2 : seqK (DenK defs reg (lam% S(A("COMP"), A("not"), A("eq"))))
      (((key x :: r.map key).dropLast.zip (r.map key)).map fun p => V.q #[p.1, p.2]) =
      some (((key x :: r.map key).dropLast.zip (r.map key)).map fun p => Mu.tv (!veq p.1 p.2),
        3 * ((key x :: r.map key).dropLast.zip (r.map key)).length) := by
    rw [seqK_map]
    exact seqK_const _ _ 3 _ fun p _ => by
      simp only [kC hd.base, Steps.compR, k_eq hd, k_not hd, Option.bind_some, Option.map_some]
  refine count_of (Den_rv_flags hd key (x :: r) hne hk) ?_
  rw [kD hd.rv_flags, rv_flags_body]
  simp only [kC hd.base, kS hd.base, kK hd.base, kA hd.base, Steps.compR, seqK, hx, hm, k_tlr hd, k_tl hd,
    k_trans2 hd _ _ hz, hm2, k_apndl hd, Option.bind_some, Option.map_some]
  refine congrArg some ?_
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_zip, List.length_dropLast,
    Nat.add_sub_cancel, Nat.min_self]
  omega

theorem k_rv_starts (S : List V) (hne : S ≠ []) (hS : Small S.length)
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    Within defs reg (.s "rmap:rv_starts") (.q S.toArray)
      (.q (((List.range S.length).filter fun i => (i == 0) || fdK key S (i - 1)).map nI).toArray)
      (66 + 31 * S.length + iotaK S.length) := by
  have hz : ((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).length =
      (nums 1 S.length).length := by simp [nums]
  obtain ⟨K, hm, hK⟩ : ∃ K, seqK (DenK defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1),
      K(A("T")))), S(A("CONS"), N(2)), K(PHI()))))
      ((((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).zip (nums 1 S.length)).map
        fun p => V.q #[p.1, p.2]) =
      some (((List.range S.length).map fun i => if (i == 0) || fdK key S (i - 1) then [V.n ((1 + i : Nat) : Int)]
        else []).map fun l => V.q l.toArray, K) ∧ K ≤ ((List.range S.length).map fun _ => 25).sum := by
    rw [nums, List.zip_map', List.map_map, List.map_map, seqK_map]
    exact seqK_within (fun i : Nat => DenK defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1),
        K(A("T")))), S(A("CONS"), N(2)), K(PHI())))
        (.q #[Mu.tv ((i == 0) || fdK key S (i - 1)), V.n ((1 + i : Nat) : Int)]))
      ((fun l : List V => V.q l.toArray) ∘ fun i => if (i == 0) || fdK key S (i - 1) then [V.n ((1 + i : Nat) : Int)]
        else []) (fun _ => 25) (List.range S.length) (fun i _ => by
        simp only [Function.comp_apply]
        generalize ((i == 0) || fdK key S (i - 1)) = c
        have ht : DenK defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), N(1), K(A("T")))))
            (.q #[Mu.tv c, V.n ((1 + i : Nat) : Int)]) = some (Mu.tv c, 16) := by
          simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, k_eq hd, veq_tv_T, Option.bind_some,
            Option.map_some, List.length_cons, List.length_nil]
        rw [kIf hd.base, ht]
        cases c with
        | true =>
          refine ⟨25, ?_, Nat.le_refl _⟩
          simp only [Option.bind_some, isT_tv, ite_true, kS hd.base, seqK, kN2, Option.map_some, List.length_cons,
            List.length_nil]
        | false =>
          refine ⟨22, ?_, by omega⟩
          simp only [Option.bind_some, isT_tv, Bool.false_eq_true, ite_false, kK hd.base, Option.map_some])
  rw [List.map_const', List.sum_replicate_nat, List.length_range] at hK
  have hfl := k_flatten hd (reg := reg) ((List.range S.length).map fun i =>
    if (i == 0) || fdK key S (i - 1) then [V.n ((1 + i : Nat) : Int)] else [])
  rw [List.length_map, List.length_range] at hfl
  obtain ⟨c, hio, hcle⟩ := k_iota hd (reg := reg) S.length (by unfold Small at hS; omega)
  refine ⟨1 + (1 + (1 + (6 + 2 + ((31 + 5 * S.length) + ((1 + (0 + 1 + c)) + 0))) + 1 + (1 + K) + (20 + S.length))),
    count_of (Den_rv_starts hd key S hne hS hk) ?_, by unfold iotaK; omega⟩
  rw [kD hd.rv_starts, rv_starts_body]
  simp only [kC hd.base, kS hd.base, kA hd.base, Steps.compR, seqK, k_rv_flags hd key S hne hk, k_length hd,
    hio, k_trans2 hd _ _ hz, hm, hfl, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
  exact congrArg some (by omega)

/-- A run of c members, from the places of its first and last: at most 97 + 110c. -/
theorem k_rv_run (S : List V) (b e : Nat) (hbe : b ≤ e) (he : e < S.length) (hS : Small S.length) :
    Within defs reg (.s "rmap:rv_run") (.q #[.q #[nI b, nI e], .q S.toArray]) (.q (runAt S (b, e)).toArray)
      (97 + 110 * (e - b + 1)) := by
  have h1 : DenK defs reg (.s "-") (.q #[.n ((e + 1 : Nat) : Int), .n ((b + 1 : Nat) : Int)]) =
      some (.n ((e - b : Nat) : Int), 1) := by
    rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; congr 3; omega
  have h2 : DenK defs reg (.s "+") (.q #[.n ((e - b : Nat) : Int), .n 1]) =
      some (.n ((e - b + 1 : Nat) : Int), 1) := by
    rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  have h3 : DenK defs reg (.s "-") (.q #[.n ((b + 1 : Nat) : Int), .n 1]) = some (.n (b : Int), 1) := by
    rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  obtain ⟨c, hio, hcle⟩ := k_iota_lin hd (reg := reg) (e - b + 1) (by omega)
  have hplus : seqK (DenK defs reg (.s "+")) ((nums 1 (e - b + 1)).map fun y => V.q #[y, .n (b : Int)]) =
      some (nums (b + 1) (e - b + 1), 1 * (e - b + 1)) := by
    rw [nums, List.map_map, nums]
    have := seqK_const (fun i : Nat => DenK defs reg (.s "+") (.q #[.n ((1 + i : Nat) : Int), .n (b : Int)]))
      (fun i => V.n ((b + 1 + i : Nat) : Int)) 1 (List.range (e - b + 1)) (by
        intro i hi
        simp only [List.mem_range] at hi
        rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
        congr 3; omega)
    rw [List.length_range] at this
    rw [← this, seqK_map]
    rfl
  have happ : seqK (DenK defs reg (.s "apply")) ((nums (b + 1) (e - b + 1)).map fun y => V.q #[y, .q S.toArray]) =
      some (runAt S (b, e), 2 * (e - b + 1)) := by
    rw [nums, List.map_map, runAt]
    have := seqK_const (fun i : Nat => DenK defs reg (.s "apply")
        (.q #[.n ((b + 1 + i : Nat) : Int), .q S.toArray]))
      (fun j => S.getD (b + j) dV) 2 (List.range (e - b + 1)) (by
        intro i hi
        simp only [List.mem_range] at hi
        rw [k_place hd S (b + 1 + i) (by omega) (by omega)]
        simp only [show b + 1 + i - 1 = b + i by omega]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show b + i < S.length by omega)])
    rw [List.length_range] at this
    rw [← this, seqK_map]
    rfl
  refine ⟨74 + 3 * (e - b + 1) + c, ?_, by omega⟩
  rw [kD hd.rv_run, rv_run_body]
  simp only [kC hd.base, kS hd.base, kK hd.base, kA hd.base, Steps.compR, seqK, kN1, kN2, h1, h2, h3, hio, k_distr hd,
    hplus, happ, Option.bind_some, Option.map_some]
  refine congrArg some (Prod.ext rfl ?_)
  simp only [List.length_cons, List.length_nil]
  omega

omit hd in
/-- The runs' members are the list's. -/
theorem pairs_sum : ∀ (F : List Nat) (lo top : Nat), (∀ x ∈ F, lo ≤ x) → F.Pairwise (· < ·) → (∀ x ∈ F, x < top) →
    lo ≤ top → (((lo :: F.map (· + 1)).zip (F ++ [top])).map fun p => p.2 - p.1 + 1).sum = top + 1 - lo
  | [], lo, top, _, _, _, h => by simp; omega
  | f :: F, lo, top, hlo, hp, ht, h => by
    rw [List.pairwise_cons] at hp
    have h1 := hlo f (by simp)
    have h2 := ht f (by simp)
    have ih := pairs_sum F (f + 1) top (fun x hx => hp.1 x hx) hp.2 (fun x hx => ht x (by simp [hx])) h2
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

theorem k_rv_cut (S : List V) (m : Nat) (hm : S.length = m + 1) (hS : Small S.length) :
    Within defs reg (.s "rmap:rv_cut")
      (.q #[.q S.toArray, .q ((0 :: ((List.range m).filter (fdK key S)).map (· + 1)).map nI).toArray])
      (encR (DS.runsL (sameK key) S)) (59 + 223 * S.length) := by
  have hcut := cut_runs key S m hm
  have hsingle := runs_single key S
  rw [cutsOf] at hcut
  generalize hF : (List.range m).filter (fdK key S) = F at hcut ⊢
  have hFlt : ∀ x ∈ F, x < m := fun x hx => by rw [← hF] at hx; simpa using (List.mem_filter.mp hx).1
  have hFl : F.length ≤ m := by
    rw [← hF]
    have := List.length_filter_le (fdK key S) (List.range m)
    rwa [List.length_range] at this
  have hL1 := k_length hd (reg := reg) S
  have hL2 := k_length hd (reg := reg) ((0 :: F.map (· + 1)).map nI)
  simp only [List.length_map, List.length_cons] at hL2
  have hc : DenK defs reg cutEq (.q #[.q S.toArray, .q ((0 :: F.map (· + 1)).map nI).toArray]) =
      some (Mu.tv (decide (F.length = m)), 16) := by
    have hq : veq (.n (S.length : Int)) (.n ((F.length + 1 : Nat) : Int)) = decide (F.length = m) := by
      rw [hm]
      by_cases h : F.length = m
      · subst h; simp [veq]
      · simp only [veq, h, decide_false]
        simp; omega
    simp only [cutEq, kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2, hL1, hL2, k_eq hd, hq, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  by_cases hfm : F.length = m
  · have hall : ∀ i, i + 1 < S.length → fdK key S i = true := by
      intro i hi
      have := List.length_filter_eq_length_iff.mp (by rw [hF, hfm]; simp : ((List.range m).filter (fdK key S)).length =
        (List.range m).length)
      exact this i (by simp; omega)
    rw [hsingle hall]
    refine ⟨1 + (1 + 16 + (1 + (0 + 1 + (1 + 8 * S.length)))), ?_, by omega⟩
    have hm1 : seqK (DenK defs reg (lam% S(A("CONS"), A("id")))) S = some (S.map fun y => V.q #[y], 8 * S.length) :=
      seqK_const _ _ 8 S fun y _ => by
        simp only [kS hd.base, kId hd.base, seqK, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
    rw [kD hd.rv_cut, rv_cut_body, kIf hd.base, hc]
    simp only [hfm, decide_true, isT_tv, ite_true, cutOne, kC hd.base, Steps.compR, kN1, kA hd.base, hm1,
      Option.bind_some, Option.map_some, encR, List.map_map, Function.comp_def]
  · have hpw : F.Pairwise (· < ·) := by rw [← hF]; exact (List.pairwise_lt_range).filter _
    have hle := pairs_le F 0 m (fun _ _ => Nat.zero_le _) hpw hFlt (Nat.zero_le _)
    have hsum := pairs_sum F 0 m (fun _ _ => Nat.zero_le _) hpw hFlt (Nat.zero_le _)
    have hE : ∀ p ∈ (0 :: F.map (· + 1)).zip (F ++ [m]), p.2 < S.length := by
      intro p hp
      have := (List.of_mem_zip hp).2
      simp at this
      rcases this with h | h
      · have := hFlt _ h; omega
      · omega
    have hzl : ((0 :: F.map (· + 1)).zip (F ++ [m])).length = F.length + 1 := by simp
    obtain ⟨RS, hrun, hcost⟩ : ∃ K, seqK (DenK defs reg (.s "rmap:rv_run"))
        (((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p => V.q #[V.q #[nI p.1, nI p.2], .q S.toArray]) =
        some (((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p => V.q (runAt S p).toArray, K) ∧
          K ≤ (((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p => 97 + 110 * (p.2 - p.1 + 1)).sum := by
      rw [seqK_map]
      exact seqK_within _ _ _ _ fun p hp => k_rv_run hd S p.1 p.2 (hle p hp) (hE p hp) hS
    have h1 : ∀ l : List (Nat × Nat), (l.map fun p => 97 + 110 * (p.2 - p.1 + 1)).sum =
        97 * l.length + 110 * (l.map fun p => p.2 - p.1 + 1).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [h1, hzl, hsum] at hcost
    refine ⟨59 + 16 * F.length + RS, ?_, by omega⟩
    have hmin : seqK (DenK defs reg (lam% S(A("COMP"), A("-"), S(A("CONS"), A("id"), K(N(1))))))
        (F.map fun i => nI (i + 1)) = some (F.map nI, 16 * F.length) := by
      rw [seqK_map]
      refine seqK_const _ _ 16 F fun i hi => ?_
      have := hFlt i hi
      have hs : DenK defs reg (.s "-") (.q #[nI (i + 1), .n 1]) = some (nI i, 1) := by
        simp only [nI]
        rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
        congr 3; omega
      simp only [kC hd.base, kS hd.base, kK hd.base, kId hd.base, Steps.compR, seqK, hs, Option.bind_some,
        Option.map_some, List.length_cons, List.length_nil]
    have hst : ((0 :: F.map (· + 1)).map nI) = nI 0 :: F.map fun i => nI (i + 1) := by
      simp [Function.comp_def]
    have hB : F.map nI ++ [V.n (S.length : Int)] = (F ++ [m]).map nI := by simp [hm]
    have hz : ((0 :: F.map (· + 1)).map nI).length = ((F ++ [m]).map nI).length := by simp
    have ht := k_trans2 hd (reg := reg) _ _ hz
    rw [List.zip_map, List.map_map] at ht
    have htl : DenK defs reg (.s "tl") (.q ((0 :: F.map (· + 1)).map nI).toArray) =
        some (.q (F.map fun i => nI (i + 1)).toArray, 1) := by
      rw [hst, k_tl hd]
    have ha := k_apndr hd (reg := reg) (F.map nI) (.n (S.length : Int))
    rw [hB] at ha
    have hdr := k_distr hd (reg := reg) (((0 :: F.map (· + 1)).zip (F ++ [m])).map
      ((fun p : V × V => V.q #[p.1, p.2]) ∘ Prod.map nI nI)) (.q S.toArray)
    rw [List.map_map] at hdr
    have hrun' : seqK (DenK defs reg (.s "rmap:rv_run")) (((0 :: F.map (· + 1)).zip (F ++ [m])).map
        ((fun y => V.q #[y, .q S.toArray]) ∘ (fun p : V × V => V.q #[p.1, p.2]) ∘ Prod.map nI nI)) = _ := hrun
    rw [kD hd.rv_cut, rv_cut_body, kIf hd.base, hc]
    simp only [hfm, decide_false, isT_tv, Bool.false_eq_true, ite_false, kC hd.base, kS hd.base, kA hd.base,
      Steps.compR, seqK, kN1, kN2, htl, hmin, hL1, ha, ht, hdr, hrun', Option.bind_some, Option.map_some]
    refine congrArg some (Prod.ext ?_ ?_)
    · rw [encR, ← hcut, List.map_map]; rfl
    · simp only [List.length_cons, List.length_nil]
      omega

/-- The most steps rmap:runs takes at n members. -/
def runsK (n : Nat) : Nat := 142 + 254 * n + iotaK n

/-- rmap:runs: a list cut where a member's key is not the next one's. -/
theorem k_runs (S : List V) (hS : Small S.length)
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    Within defs reg (.s "rmap:runs") (.q S.toArray) (encR (DS.runsL (sameK key) S)) (runsK S.length) := by
  match S, hS, hk with
  | [], _, _ =>
    refine ⟨1 + (1 + 1 + 5), ?_, by unfold runsK; omega⟩
    rw [kD hd.runs, runs_body, kIf hd.base, k_null hd]
    simp only [List.isEmpty_nil, Option.bind_some, isT_tv, ite_true, kK hd.base, Option.map_some]
    rfl
  | [x], _, _ =>
    refine ⟨1 + (1 + 1 + (1 + (1 + (0 + 1 + 1)) + 8)), ?_, by unfold runsK; omega⟩
    rw [kD hd.runs, runs_body, kIf hd.base, k_null hd]
    simp only [List.isEmpty_cons, List.isEmpty_nil, Option.bind_some, isT_tv, Bool.false_eq_true, ite_false, ite_true,
      kIf hd.base, kC hd.base, Steps.compR, k_tl hd, k_null hd, kS hd.base, kId hd.base, seqK, Option.map_some,
      List.length_cons, List.length_nil]
    rfl
  | x :: y :: r, hS, hk =>
    obtain ⟨c, h1, hc⟩ := k_rv_cut hd (reg := reg) key (x :: y :: r) (r.length + 1) rfl hS
    obtain ⟨s, hst, hs⟩ := k_rv_starts hd (reg := reg) key (x :: y :: r) (by simp) hS hk
    rw [starts_eq key _ (r.length + 1) rfl] at hst
    refine ⟨1 + (1 + 1 + (1 + (1 + (0 + 1 + 1)) + (1 + (0 + (6 + 2 + (1 + (s + 0))) + c)))), ?_, ?_⟩
    · rw [kD hd.runs, runs_body, kIf hd.base, k_null hd]
      simp only [List.isEmpty_cons, Option.bind_some, isT_tv, Bool.false_eq_true, ite_false, kIf hd.base, kC hd.base,
        Steps.compR, k_tl hd, k_null hd, kS hd.base, kId hd.base, seqK, hst, h1, Option.map_some, List.length_cons,
        List.length_nil]
    · unfold runsK
      omega

end runs

end Core
