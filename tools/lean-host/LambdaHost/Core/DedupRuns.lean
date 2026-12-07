import LambdaHost.Core.Dedup
/-
THETA:DEDUP MEETS THE CORE'S DEDUP, FOR EVERY LIST THE MU CAN COUNT. rmap:runs cuts sorted members into runs of equal
keys (Den_runs, by the positions where the key changes), rmap:vtext gives each object the text vt (Den_vtext), a code
no two objects share (DS.vt_inj), and theta:dedup_sorted, the pipeline over them, answers dedupL (Den_dedup_sorted,
through DS.dedup_sort). theta:dedup_fold answers dedupL for any list (Den_dedup_fold). So theta:dedup answers dedupL
for every list of fewer than 2^63 - 1 members (Den_dedup): DedupSpec, bounded.

Unbounded, DedupSpec is false, not merely unproved. Over 64 members theta:dedup runs theta:dedup_sorted, which pairs
the members with their positions by trans of the list and theta:iota of its length. theta:iota of n counts 1, 2, ...
until its counter passes n, so for n = 2^63 - 1 it computes 2^63 - 1 + 1 with +, which Mu.num refuses as past MAX:
theta:iota answers nothing (Den_iota_over), so theta:dedup answers nothing on any list of 2^63 - 1 members
(Den_dedup_over), where DedupSpec asks for dedupL. not_dedupSpec states it: no definitions meeting DedupDefs meet
DedupSpec. The bound 2^63 - 1 is exact: below it every count the pipeline makes stays at or under MAX.

The verdict over a relation applies theta:dedup to the relation and to its keys, neither longer than the relation, so
it holds under the mu for any relation of fewer than 2^63 - 1 facts with no other hypothesis (compileUCr_mu_small).
dedupTable is coreTable with theta:dedup and the definitions it calls; it meets DedupDefs (dedupTable_defs), so
dedup_lambda and compileUCr_lambda hold of lambda/base's definitions as written.
-/

namespace Core
open Mu Algebra

/-! ## trans on two rows, tlr, le on texts -/

theorem foldlM_push {α β : Type} (F : Array β → α → Except String (Array β)) (g : α → β) :
    ∀ (cs : List α) (acc : Array β), (∀ c ∈ cs, ∀ acc, F acc c = .ok (acc.push (g c))) →
      cs.foldlM F acc = .ok (acc ++ (cs.map g).toArray)
  | [], acc, _ => by simp; rfl
  | c :: cs, acc, h => by
    rw [List.foldlM_cons, h c (by simp) acc]
    show List.foldlM F (acc.push (g c)) cs = _
    rw [foldlM_push F g cs _ (fun c' hc' => h c' (by simp [hc']))]
    simp

theorem prim_trans2 (a b : List V) (h : a.length = b.length) :
    Mu.prim "trans" (.q #[.q a.toArray, .q b.toArray]) =
      some (.ok (.q ((a.zip b).map fun p => V.q #[p.1, p.2]).toArray)) := by
  simp [Mu.prim, Mu.seq]
  rw [foldlM_push _ (fun c => V.q #[a[c]?.getD default, b[c]?.getD default])]
  · show Except.ok _ = Except.ok _
    congr 2
    rw [Array.empty_append]
    congr 1
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp at h1
      simp [List.getElem_range', h1, show i < b.length by omega]
  · intro c hc acc
    simp at hc
    have h1 : ¬ a.length ≤ c := by omega
    have h2 : ¬ b.length ≤ c := by omega
    simp [h1, h2]
    rfl

section prims2
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_trans2 (a b : List V) (h : a.length = b.length) :
    Den defs reg (.s "trans") (.q #[.q a.toArray, .q b.toArray]) =
      some (.q ((a.zip b).map fun p => V.q #[p.1, p.2]).toArray) := by
  rw [eP hd.trans (by decide)]
  simp only [primOr, prim_trans2 a b h]
  rfl

theorem Den_tlr_v (x : V) (l : List V) :
    Den defs reg (.s "tlr") (.q (x :: l).toArray) = some (.q (x :: l).dropLast.toArray) := by
  rw [eP hd.tlr (by decide)]
  simp [primOr, Mu.prim, Mu.seq, List.dropLast_eq_take]

theorem Den_le_s (a b : String) :
    Den defs reg (.s "le") (.q #[.s a, .s b]) = some (Mu.tv (compare a b != .gt)) := by
  rw [eP hd.le (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]

end prims2

/-! ## Runs, by position -/

/-- A placeholder member, for positions past a list's end. -/
abbrev dV : V := .q #[]

theorem filter_range_succ (p : Nat → Bool) (m : Nat) :
    (List.range (m + 1)).filter p =
      (if p 0 then [0] else []) ++ ((List.range m).filter (fun i => p (i + 1))).map (· + 1) := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases p 0 <;> simp [Function.comp_def]

theorem lastsL_idx (same : V → V → Bool) : ∀ S : List V, DS.lastsL same S =
    ((List.range S.length).filter fun i => (i + 1 == S.length) || !same (S.getD i dV) (S.getD (i + 1) dV)).map
      (S.getD · dV)
  | [] => rfl
  | [x] => by simp [DS.lastsL]
  | x :: y :: r => by
    rw [DS.lastsL, lastsL_idx same (y :: r), show (x :: y :: r).length = (y :: r).length + 1 from rfl,
      filter_range_succ _ (y :: r).length]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_append, List.map_map, Function.comp_def]
    have h0 : ((0 + 1 == (y :: r).length + 1) || !same x y) = !same x y := by simp
    rw [h0]
    by_cases h : same x y <;> simp [h]

/-- Whether the members at i and i+1 differ in their keys. -/
def fdK (key : V → V) (S : List V) (i : Nat) : Bool := !veq (key (S.getD i dV)) (key (S.getD (i + 1) dV))

theorem starts_eq (key : V → V) (S : List V) (m : Nat) (hm : S.length = m + 1) :
    (List.range S.length).filter (fun i => (i == 0) || fdK key S (i - 1)) =
      0 :: ((List.range m).filter (fdK key S)).map (· + 1) := by
  rw [hm, filter_range_succ]
  simp

theorem ends_eq (key : V → V) (S : List V) (m : Nat) (hm : S.length = m + 1) :
    (List.range S.length).filter (fun i => (i + 1 == S.length) || fdK key S i) =
      (List.range m).filter (fdK key S) ++ [m] := by
  rw [hm, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    simp at hi
    have : (i + 1 == m + 1) = false := by simp; omega
    simp [this]
  · simp

theorem pairs_le : ∀ (F : List Nat) (lo top : Nat), (∀ x ∈ F, lo ≤ x) → F.Pairwise (· < ·) → (∀ x ∈ F, x < top) →
    lo ≤ top → ∀ p ∈ (lo :: F.map (· + 1)).zip (F ++ [top]), p.1 ≤ p.2
  | [], lo, top, _, _, _, h => by simp; omega
  | f :: F, lo, top, hlo, hp, ht, h => by
    intro p hp'
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp'
    rcases hp' with rfl | hp'
    · exact hlo f (by simp)
    · rw [List.pairwise_cons] at hp
      exact pairs_le F (f + 1) top (fun x hx => hp.1 x hx) hp.2 (fun x hx => ht x (by simp [hx]))
        (ht f (by simp)) p hp'

theorem runs_body : L.«rmap:runs» = lam% S(A("COND"), A("null"), K(PHI()), S(A("COND"), S(A("COMP"), A("null"), A("tl")),
    S(A("CONS"), A("id")), S(A("COMP"), A("rmap:rv_cut"), S(A("CONS"), A("id"), A("rmap:rv_starts"))))) := rfl
theorem rv_flags_body : L.«rmap:rv_flags» = lam% S(A("COMP"), A("apndl"), S(A("CONS"), K(A("T")), S(A("COMP"),
    S(A("ALPHA"), S(A("COMP"), A("not"), A("eq"))), S(A("COMP"), A("trans"), S(A("CONS"), S(A("COMP"), A("tlr"),
    S(A("ALPHA"), N(1))), S(A("COMP"), A("tl"), S(A("ALPHA"), N(1)))))))) := rfl
theorem rv_starts_body : L.«rmap:rv_starts» = lam% S(A("COMP"), A("theta:flatten"), S(A("ALPHA"), S(A("COND"),
    S(A("COMP"), A("eq"), S(A("CONS"), N(1), K(A("T")))), S(A("CONS"), N(2)), K(PHI()))), S(A("COMP"), A("trans"),
    S(A("CONS"), A("rmap:rv_flags"), S(A("COMP"), A("theta:iota"), A("length"))))) := rfl
def cutEq : V := lam% S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("length"), N(1)), S(A("COMP"), A("length"), N(2))))
def cutOne : V := lam% S(A("COMP"), S(A("ALPHA"), S(A("CONS"), A("id"))), N(1))
def cutEnds : V := lam% S(A("COMP"), A("apndr"), S(A("CONS"), S(A("COMP"), S(A("ALPHA"), S(A("COMP"), A("-"),
  S(A("CONS"), A("id"), K(N(1))))), S(A("COMP"), A("tl"), N(2))), S(A("COMP"), A("length"), N(1))))
theorem rv_cut_body : L.«rmap:rv_cut» = .q #[.s "COND", cutEq, cutOne, lam% S(A("COMP"), S(A("ALPHA"), A("rmap:rv_run")),
    A("distr"), S(A("CONS"), S(A("COMP"), A("trans"), S(A("CONS"), N(2), S(A("COMP"), A("apndr"), S(A("CONS"),
    S(A("COMP"), S(A("ALPHA"), S(A("COMP"), A("-"), S(A("CONS"), A("id"), K(N(1))))), S(A("COMP"), A("tl"), N(2))),
    S(A("COMP"), A("length"), N(1)))))), N(1)))] := rfl
theorem rv_run_body : L.«rmap:rv_run» = lam% S(A("COMP"), S(A("ALPHA"), A("apply")), A("distr"), S(A("CONS"),
    S(A("COMP"), S(A("ALPHA"), A("+")), A("distr"), S(A("CONS"), S(A("COMP"), A("theta:iota"), S(A("COMP"), A("+"),
    S(A("CONS"), S(A("COMP"), A("-"), S(A("CONS"), S(A("COMP"), N(2), N(1)), S(A("COMP"), N(1), N(1)))), K(N(1))))),
    S(A("COMP"), A("-"), S(A("CONS"), S(A("COMP"), N(1), N(1)), K(N(1)))))), N(2))) := rfl

theorem flatten_ite {α β : Type} (p : α → Bool) (g : α → β) :
    ∀ l : List α, (l.map fun a => if p a then [g a] else []).flatten = (l.filter p).map g
  | [] => rfl
  | a :: l => by cases h : p a <;> simp [h, flatten_ite p g l]

/-- A position as the mu counts it, from 1. -/
abbrev nI (i : Nat) : V := .n ((i + 1 : Nat) : Int)

theorem veq_tv_T (b : Bool) : veq (Mu.tv b) (.s "T") = b := by cases b <;> rfl

section runs
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (key : V → V)
include hd

theorem Den_rv_flags (S : List V) (hne : S ≠ [])
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    Den defs reg (.s "rmap:rv_flags") (.q S.toArray) =
      some (.q ((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).toArray) := by
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hm : (x :: r).mapM (Den defs reg (.n 1)) = some (key x :: r.map key) := by
    rw [mapM_some _ key _ (fun y hy => by rw [eN]; exact hk y hy)]; rfl
  have hz : (key x :: r.map key).dropLast.length = (r.map key).length := by simp
  have hm2 : (((key x :: r.map key).dropLast.zip (r.map key)).map fun p => V.q #[p.1, p.2]).mapM
      (Den defs reg (lam% S(A("COMP"), A("not"), A("eq")))) =
      some (((key x :: r.map key).dropLast.zip (r.map key)).map fun p => Mu.tv (!veq p.1 p.2)) := by
    apply mapM_map_some
    intro p _
    simp [eC hd.base, compL, Den_eq_v hd, Den_not_v hd]
  rw [Den_def defs reg hd.rv_flags, rv_flags_body]
  have hl : (#[x] ++ r.toArray : Array V) = (x :: r).toArray := by simp
  simp [eC hd.base, eS hd.base, eK hd.base, compL]
  simp only [eA hd.base, hm, Option.map_some, Option.bind_some, Den_tlr_v hd, Den_tl_v hd]
  simp only [Function.comp_apply, Option.map_some, Option.bind_some, Den_trans2 hd _ _ hz]
  simp only [eA hd.base, hm2, Option.map_some, Option.bind_some, Function.comp_apply]
  rw [Den_apndl_v hd]
  congr 3
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp at h1
    simp [fdK, List.getElem_dropLast, List.getD_eq_getElem?_getD, h1]
    cases j with
    | zero => rfl
    | succ k => simp [List.getElem?_eq_getElem (show k < r.length by omega)]

theorem Den_rv_starts (S : List V) (hne : S ≠ []) (hS : Small S.length)
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    Den defs reg (.s "rmap:rv_starts") (.q S.toArray) =
      some (.q (((List.range S.length).filter fun i => (i == 0) || fdK key S (i - 1)).map nI).toArray) := by
  have hz : ((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).length =
      (nums 1 S.length).length := by simp [nums]
  have hm : ((((List.range S.length).map fun i => Mu.tv ((i == 0) || fdK key S (i - 1))).zip (nums 1 S.length)).map
      fun p => V.q #[p.1, p.2]).mapM (Den defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1),
        K(A("T")))), S(A("CONS"), N(2)), K(PHI())))) =
      some (((List.range S.length).map fun i => if (i == 0) || fdK key S (i - 1) then [V.n ((i + 1 : Nat) : Int)]
        else []).map fun l => V.q l.toArray) := by
    rw [nums, List.zip_map', List.map_map, List.map_map]
    apply mapM_map_some
    intro i _
    simp only [Function.comp_apply]
    rw [eIf hd.base]
    simp [eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN2, Den_eq_v hd, veq_tv_T]
    by_cases hc : ((i == 0) || fdK key S (i - 1)) = true
    · simp only [hc, isT_tv, ite_true]
      simp [Int.add_comm]
      intro h0
      simp at hc
      exact hc.resolve_left h0
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, isT_tv]
      simp
      simpa using hc
  rw [Den_def defs reg hd.rv_starts, rv_starts_body]
  simp [eC hd.base, eS hd.base, compL, Den_rv_flags hd key S hne hk, Den_length_v hd, Den_iota hd S.length hS]
  rw [Den_trans2 hd _ _ hz]
  simp only [Option.bind_some, eA hd.base, hm, Option.map_some, Den_flatten hd.toCoreDefs]
  congr 3
  rw [flatten_ite]

theorem Den_rv_run (S : List V) (b e : Nat) (hbe : b ≤ e) (he : e < S.length) (hS : Small S.length) :
    Den defs reg (.s "rmap:rv_run") (.q #[.q #[nI b, nI e], .q S.toArray]) =
      some (.q ((List.range (e - b + 1)).map fun j => S.getD (b + j) dV).toArray) := by
  have h1 : Den defs reg (.s "-") (.q #[.n ((e + 1 : Nat) : Int), .n ((b + 1 : Nat) : Int)]) =
      some (.n ((e - b : Nat) : Int)) := by
    rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; congr 2; omega
  have h2 : Den defs reg (.s "+") (.q #[.n ((e - b : Nat) : Int), .n 1]) = some (.n ((e - b + 1 : Nat) : Int)) := by
    rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  have h3 : Den defs reg (.s "-") (.q #[.n ((b + 1 : Nat) : Int), .n 1]) = some (.n (b : Int)) := by
    rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  have hio := Den_iota hd (reg := reg) (e - b + 1) (by omega)
  have hplus : ((nums 1 (e - b + 1)).map fun y => V.q #[y, .n (b : Int)]).mapM (Den defs reg (.s "+")) =
      some (nums (b + 1) (e - b + 1)) := by
    rw [nums, List.map_map, nums]
    apply mapM_map_some
    intro i hi
    simp at hi
    simp only [Function.comp_apply]
    rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
    congr 2; omega
  have happ : ((nums (b + 1) (e - b + 1)).map fun y => V.q #[y, .q S.toArray]).mapM (Den defs reg (.s "apply")) =
      some ((List.range (e - b + 1)).map fun j => S.getD (b + j) dV) := by
    rw [nums, List.map_map]
    apply mapM_map_some
    intro i hi
    simp at hi
    simp only [Function.comp_apply]
    rw [Den_apply_v hd, show ((b + 1 + i : Nat) : Int) = ((b + i + 1 : Nat) : Int) by omega,
      eNi S (b + i + 1) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show b + i < S.length by omega)]
  rw [Den_def defs reg hd.rv_run, rv_run_body]
  push_cast at hio h2
  simp [eC hd.base, eS hd.base, eK hd.base, eA hd.base, compL, eN1, eN2, h1, h2, h3, hio, Den_distr_v hd, hplus,
    happ]

theorem Den_rv_cut (S : List V) (m : Nat) (hm : S.length = m + 1) (hS : Small S.length) :
    ∃ RL : List (List V), Den defs reg (.s "rmap:rv_cut")
        (.q #[.q S.toArray, .q ((0 :: ((List.range m).filter (fdK key S)).map (· + 1)).map nI).toArray]) =
        some (encR RL) ∧ (∀ r ∈ RL, r ≠ [] ∧ ∀ z ∈ r, z ∈ S) ∧
        RL.map (·.getLast?) = (((List.range m).filter (fdK key S)) ++ [m]).map fun i => some (S.getD i dV) := by
  generalize hF : (List.range m).filter (fdK key S) = F
  have hFlt : ∀ x ∈ F, x < m := fun x hx => by rw [← hF] at hx; simpa using (List.mem_filter.mp hx).1
  rw [Den_def defs reg hd.rv_cut, rv_cut_body, eIf hd.base]
  have hc : Den defs reg cutEq (.q #[.q S.toArray, .q ((0 :: F.map (· + 1)).map nI).toArray]) =
      some (Mu.tv (decide (F.length = m))) := by
    simp [cutEq, eC hd.base, eS hd.base, compL, eN1, eN2, Den_length_v hd, Den_eq_v hd, veq, hm]
    congr 1
    by_cases h : F.length = m <;> simp [h] <;> omega
  rw [hc]
  by_cases hfm : F.length = m
  · -- every member starts a run
    have hall : F = List.range m := by
      rw [← hF]
      apply List.filter_eq_self.mpr
      intro a ha
      have := List.length_filter_eq_length_iff.mp (by rw [hF, hfm]; simp : ((List.range m).filter (fdK key S)).length =
        (List.range m).length)
      exact this a ha
    refine ⟨S.map fun x => [x], ?_, ?_, ?_⟩
    · have hm1 : S.mapM (Den defs reg (lam% S(A("CONS"), A("id")))) = some (S.map fun y => V.q #[y]) :=
        mapM_some _ _ S (fun y _ => by simp [eS hd.base, eId hd.base])
      simp [hfm, isT_tv, cutOne, eC hd.base, compL, eN1, eA hd.base, hm1, encR, Function.comp_def]
    · intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      simp [hx]
    · rw [hall, ← List.range_succ, Nat.succ_eq_add_one, ← hm]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp at h1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · -- runs from each start to the member before the next start
    have hpw : F.Pairwise (· < ·) := by rw [← hF]; exact (List.pairwise_lt_range).filter _
    have hle := pairs_le F 0 m (fun _ _ => Nat.zero_le _) hpw hFlt (Nat.zero_le _)
    have hE : ∀ p ∈ (0 :: F.map (· + 1)).zip (F ++ [m]), p.2 < S.length := by
      intro p hp
      have := (List.of_mem_zip hp).2
      simp at this
      rcases this with h | h
      · have := hFlt _ h; omega
      · omega
    have hrun : (((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p => V.q #[V.q #[nI p.1, nI p.2], .q S.toArray]).mapM
        (Den defs reg (.s "rmap:rv_run")) = some (((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p =>
          V.q ((List.range (p.2 - p.1 + 1)).map fun j => S.getD (p.1 + j) dV).toArray) := by
      apply mapM_map_some
      intro p hp
      exact Den_rv_run hd S p.1 p.2 (hle p hp) (hE p hp) hS
    refine ⟨((0 :: F.map (· + 1)).zip (F ++ [m])).map fun p =>
      (List.range (p.2 - p.1 + 1)).map fun j => S.getD (p.1 + j) dV, ?_, ?_, ?_⟩
    · have hmin : Den defs reg (lam% S(A("ALPHA"), S(A("COMP"), A("-"), S(A("CONS"), A("id"), K(N(1))))))
          (V.q (List.map (nI ∘ fun x => x + 1) F).toArray) = some (.q (F.map nI).toArray) := by
        rw [eA hd.base, List.toList_toArray]
        rw [mapM_map_some _ _ (fun i => nI i)]
        · rfl
        intro i hi
        have := hFlt i hi
        simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
        rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
        congr 2; omega
      have hA : nI 0 :: List.map (nI ∘ fun x => x + 1) F = (0 :: F.map (· + 1)).map nI := by simp
      have hB : F.map nI ++ [V.n (S.length : Int)] = (F ++ [m]).map nI := by simp [hm]
      have hz : ((0 :: F.map (· + 1)).map nI).length = ((F ++ [m]).map nI).length := by simp
      simp [hfm, isT_tv, eC hd.base, eS hd.base, compL, eN1, eN2, Den_tl_v hd, Den_length_v hd]
      rw [hmin]
      simp only [Option.bind_some, Function.comp_apply, Option.map_some]
      rw [Den_apndr' hd, hB]
      simp only [Option.bind_some, Function.comp_apply, Option.map_some]
      rw [hA, Den_trans2 hd _ _ hz]
      simp only [Option.bind_some, Function.comp_apply, Option.map_some]
      rw [Den_distr_v hd, Option.bind_some, eA hd.base, List.toList_toArray]
      simp only [List.zip_map, List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd]
      rw [hrun]
      simp [encR, Function.comp_def]
      done
    · intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      refine ⟨by simp, ?_⟩
      intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      have := hle p hp
      have := hE p hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p.1 + j < S.length by omega)]
      exact List.getElem_mem _
    · rw [List.map_map]
      have hl : ∀ p ∈ (0 :: F.map (· + 1)).zip (F ++ [m]),
          ((fun r : List V => r.getLast?) ∘ fun p : Nat × Nat => (List.range (p.2 - p.1 + 1)).map
            fun j => S.getD (p.1 + j) dV) p = ((fun i => some (S.getD i dV)) ∘ Prod.snd) p := by
        intro p hp
        have := hle p hp
        simp [List.getLast?_map, List.getLast?_range]
        congr 2; omega
      rw [List.map_congr_left hl, ← List.map_map, List.map_snd_zip (by simp)]

/-- rmap:runs: the runs of members whose keys are equal, each from its first member to its last, in order. -/
theorem Den_runs (S : List V) (hS : Small S.length)
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x)) :
    ∃ RL : List (List V), Den defs reg (.s "rmap:runs") (.q S.toArray) = some (encR RL) ∧
      (∀ r ∈ RL, r ≠ [] ∧ ∀ z ∈ r, z ∈ S) ∧
      RL.map (·.getLast?) = ((List.range S.length).filter fun i => (i + 1 == S.length) || fdK key S i).map
        fun i => some (S.getD i dV) := by
  rw [Den_def defs reg hd.runs, runs_body, eIf hd.base]
  match S, hS, hk with
  | [], _, _ => exact ⟨[], by simp [Den_null_v hd, isT_tv, eK hd.base, encR], by simp, by simp⟩
  | [x], _, _ =>
    refine ⟨[[x]], ?_, by simp, by simp⟩
    simp [Den_null_v hd, isT_tv, eIf hd.base, eC hd.base, compL, Den_tl_v hd, eS hd.base, eId hd.base, encR]
  | x :: y :: r, hS, hk =>
    obtain ⟨RL, h1, h2, h3⟩ := Den_rv_cut hd (reg := reg) key (x :: y :: r) (r.length + 1) rfl hS
    refine ⟨RL, ?_, h2, ?_⟩
    · have hst := Den_rv_starts hd (reg := reg) key (x :: y :: r) (by simp) hS hk
      rw [starts_eq key _ (r.length + 1) rfl] at hst
      simp only [Den_null_v hd, List.isEmpty_cons, isT_tv, Bool.false_eq_true, ite_false, Option.bind_some, eIf hd.base,
        eC hd.base, compL, Option.bind_eq_bind]
      simp [Den_tl_v hd, Den_null_v hd, isT_tv, eS hd.base, eId hd.base, hst]
      simpa using h1
    · rw [h3, ends_eq key _ (r.length + 1) rfl]

/-- The runs' lasts, each as its second and third: by key, the last member of each run. -/
theorem Den_runs_lasts (pos obj : V → V) (S : List V) (hS : Small S.length)
    (hk : ∀ x ∈ S, (select (m := Except String) 1 x).toOption = some (key x))
    (hpo : ∀ x ∈ S, (select (m := Except String) 2 x).toOption = some (pos x) ∧
      (select (m := Except String) 3 x).toOption = some (obj x)) :
    (Den defs reg (.s "rmap:runs") (.q S.toArray)).bind (Den defs reg (lam% S(A("ALPHA"), S(A("CONS"),
        S(A("COMP"), N(2), A("theta:last")), S(A("COMP"), N(3), A("theta:last")))))) =
      some (.q ((DS.lastsL (fun a b => veq (key a) (key b)) S).map fun x => V.q #[pos x, obj x]).toArray) := by
  obtain ⟨RL, h1, h2, h3⟩ := Den_runs hd key S hS hk
  rw [h1, Option.bind_some, encR, eA hd.base, List.toList_toArray]
  have hm : (RL.map fun r => V.q r.toArray).mapM (Den defs reg (lam% S(A("CONS"),
        S(A("COMP"), N(2), A("theta:last")), S(A("COMP"), N(3), A("theta:last"))))) =
      some (RL.map fun r => V.q #[pos (r.getLast?.getD dV), obj (r.getLast?.getD dV)]) := by
    apply mapM_map_some
    intro r hr
    obtain ⟨hne, hmem⟩ := h2 r hr
    obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hlast : (z :: l).getLast (by simp) ∈ S := hmem _ (List.getLast_mem _)
    obtain ⟨h2', h3'⟩ := hpo _ hlast
    rw [← eN (defs := defs) (reg := reg)] at h2' h3'
    simp [eS hd.base, eC hd.base, compL, Den_last hd, List.getLast?_eq_some_getLast, h2', h3']
  rw [hm, lastsL_idx]
  simp only [Option.map_some]
  congr 3
  have : (RL.map fun r => V.q #[pos (r.getLast?.getD dV), obj (r.getLast?.getD dV)]) =
      (RL.map (·.getLast?)).map (fun o => V.q #[pos (o.getD dV), obj (o.getD dV)]) := by
    simp [List.map_map, Function.comp_def]
  rw [this, h3, List.map_map, List.map_map]
  rfl

end runs

/-! ## rmap:vtext -/

/-- An atom's text, as implode reads it. -/
def txt : V → String
  | .s s => s
  | .n n => toString n
  | _ => ""

/-- Whether a value is an atom. -/
def isAtomV : V → Bool
  | .q _ => false
  | _ => true

theorem mapM_ok {α β : Type} (f : α → Except String β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_ok f g l (fun b hb => h b (by simp [hb]))]
    rfl

theorem prim_implode (sep : String) (ps : List V) (h : ∀ p ∈ ps, isAtomV p = true) :
    Mu.prim "implode" (.q #[.s sep, .q ps.toArray]) = some (.ok (.s (sep.intercalate (ps.map txt)))) := by
  simp [Mu.prim, Mu.pair, Mu.seq]
  rw [mapM_ok _ txt ps]
  · rfl
  · intro p hp
    have := h p hp
    cases p <;> simp_all [isAtomV, txt] <;> rfl

def vtN : V := lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("CONS"), K(A("n")), A("id"), K(A(";")))))
def vtS : V := lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("CONS"), K(A("s")), S(A("COMP"), A("length"),
  A("chars")), K(A(":")), A("id"))))
def vtQ : V := lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("COMP"), A("apndl"), S(A("CONS"), K(A("q")),
  S(A("COMP"), A("apndl"), S(A("CONS"), A("length"), S(A("COMP"), A("apndl"), S(A("CONS"), K(A(":")),
  S(A("ALPHA"), A("rmap:vtext"))))))))))

theorem vtext_body : L.«rmap:vtext» = .q #[.s "COND", .s "atom", .q #[.s "COND", .s "system:isnum", vtN, vtS], vtQ] :=
  rfl
theorem isnum_body : L.«system:isnum» = lam% S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"),
    S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("CONS"), A("id"))))))) := rfl

section vtext
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_implode (sep : String) (ps : List V) (h : ∀ p ∈ ps, isAtomV p = true) :
    Den defs reg (.s "implode") (.q #[.s sep, .q ps.toArray]) = some (.s (sep.intercalate (ps.map txt))) := by
  rw [eP hd.implode (by decide)]
  simp only [primOr, prim_implode sep ps h]
  rfl

theorem Den_atom (x : V) : Den defs reg (.s "atom") x = some (Mu.tv (isAtomV x)) := by
  rw [eP hd.atom (by decide)]
  cases x <;> rfl

theorem Den_chars (t : String) :
    Den defs reg (.s "chars") (.s t) = some (.q (t.toList.map fun c => V.s (String.singleton c)).toArray) := by
  rw [eP hd.chars (by decide)]
  simp [primOr, Mu.prim]

theorem Den_isnum_s (t : String) : Den defs reg (.s "system:isnum") (.s t) = some (Mu.tv false) := by
  rw [Den_def defs reg hd.isnum, isnum_body]
  simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
  rw [Den_implode hd "" [.s t] (by simp [isAtomV])]
  simp [Den_eq_v hd, veq, txt, Den_not_v hd]

theorem Den_isnum_n (k : Int) : Den defs reg (.s "system:isnum") (.n k) = some (Mu.tv true) := by
  rw [Den_def defs reg hd.isnum, isnum_body]
  simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
  rw [Den_implode hd "" [.n k] (by simp [isAtomV])]
  simp [Den_eq_v hd, veq, Den_not_v hd]

/-- rmap:vtext: an object's text, vt. -/
theorem Den_vtext : ∀ o : Obj, Den defs reg (.s "rmap:vtext") o.toV = some (.s (DS.vt o))
  | .a s => by
    rw [Den_def defs reg hd.vtext, vtext_body, eIf hd.base, Obj.toV, Den_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, ite_true]
    rw [eIf hd.base, Den_isnum_s hd]
    simp only [isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    simp [vtS, eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, Den_chars hd, Den_length_v hd]
    rw [Den_implode hd _ _ (by simp [isAtomV])]
    simp [txt, DS.vt]
  | .n k => by
    rw [Den_def defs reg hd.vtext, vtext_body, eIf hd.base, Obj.toV, Den_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, ite_true]
    rw [eIf hd.base, Den_isnum_n hd]
    simp only [isT_tv, Option.bind_some, ite_true]
    simp [vtN, eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
    rw [Den_implode hd _ _ (by simp [isAtomV])]
    simp [txt, DS.vt]
  | .q xs => by
    have ih : (Obj.toVL xs).mapM (Den defs reg (.s "rmap:vtext")) = some (xs.map fun x => V.s (DS.vt x)) := by
      rw [toVL_eq]
      apply mapM_map_some
      intro x hx
      exact Den_vtext x
    rw [Den_def defs reg hd.vtext, vtext_body, eIf hd.base, Obj.toV, Den_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    simp [vtQ, eC hd.base, eS hd.base, eK hd.base, eA hd.base, compL, ih, Den_apndl_v hd, Den_length_v hd]
    rw [Den_implode hd _ _ (by simp [isAtomV])]
    simp [txt, DS.vt, DS.vts_eq, toVL_eq, Function.comp_def]
termination_by o => sizeOf o
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hx
  omega

end vtext

/-! ## theta:dedup_sorted -/

/-- A member with its text and position, as theta:dedup_sorted holds it before the first sort. -/
def enc3 (t : String × Nat × Obj) : V := .q #[.s t.1, .n (t.2.1 : Int), t.2.2.toV]
/-- A member with its position, as the second sort holds it. -/
def enc2 (t : String × Nat × Obj) : V := .q #[.n (t.2.1 : Int), t.2.2.toV]
/-- A row's first, as a text. -/
def keyS : V → String
  | .q a => match a.toList with
    | .s t :: _ => t
    | _ => ""
  | _ => ""
/-- A row's first, as a number. -/
def keyN : V → Int
  | .q a => match a.toList with
    | .n k :: _ => k
    | _ => 0
  | _ => 0
/-- A row's member at a position from 0. -/
def at0 (i : Nat) : V → V
  | .q a => a.toList.getD i dV
  | _ => dV
/-- The order of rows by their first texts, as le answers it. -/
def leV (a b : V) : Bool := compare (keyS a) (keyS b) != .gt
/-- The order of rows by their first numbers, as le answers it. -/
def leNV (a b : V) : Bool := decide (keyN a ≤ keyN b)

theorem lastsL_map {β γ : Type} (same : β → β → Bool) (same' : γ → γ → Bool) (f : β → γ)
    (h : ∀ a b, same' (f a) (f b) = same a b) : ∀ l : List β, DS.lastsL same' (l.map f) = (DS.lastsL same l).map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := lastsL_map same same' f h (b :: l)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, DS.lastsL, h]
    split <;> simp [ih]

theorem dedup_sorted_body : L.«theta:dedup_sorted» = lam% S(A("COMP"), S(A("ALPHA"), N(2)), A("rmap:msort"),
    S(A("ALPHA"), S(A("CONS"), S(A("COMP"), N(2), A("theta:last")), S(A("COMP"), N(3), A("theta:last")))),
    A("rmap:runs"), A("rmap:msort"), S(A("ALPHA"), S(A("CONS"), S(A("COMP"), A("rmap:vtext"), N(1)), N(2), N(1))),
    S(A("COMP"), A("trans"), S(A("CONS"), A("id"), S(A("COMP"), A("theta:iota"), A("length"))))) := rfl

section sorted
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem trip_mapM : ∀ (s : Nat) (xs : List Obj),
    (((xs.map Obj.toV).zip (nums s xs.length)).map fun p => V.q #[p.1, p.2]).mapM
      (Den defs reg (lam% S(A("CONS"), S(A("COMP"), A("rmap:vtext"), N(1)), N(2), N(1)))) =
      some ((DS.trip s xs).map enc3)
  | _, [] => rfl
  | s, x :: xs => by
    rw [List.length_cons, nums_cons, List.map_cons, List.zip_cons_cons, List.map_cons, List.mapM_cons,
      trip_mapM (s + 1) xs]
    simp [eS hd.base, eC hd.base, compL, eN1, eN2, Den_vtext hd, enc3, DS.trip]

/-- theta:dedup_sorted: each member once, at its last place, for a list the mu can count. -/
theorem Den_dedup_sorted (xs : List Obj) (hn : Small xs.length) :
    Den defs reg (.s "theta:dedup_sorted") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV := by
  -- the members with their texts and positions
  have hT := trip_mapM hd (reg := reg) 1 xs
  have hTlen : (DS.trip 1 xs).length = xs.length := by
    have : ∀ s (ys : List Obj), (DS.trip s ys).length = ys.length := by
      intro s ys; induction ys generalizing s <;> simp [DS.trip, *]
    exact this 1 xs
  have hz : (xs.map Obj.toV).length = (nums 1 xs.length).length := by simp [nums]
  -- sorted by text
  have hc1 : Cmp (defs := defs) (reg := reg) (fun v => V.s (keyS v)) leV ((DS.trip 1 xs).map enc3) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [enc3, keyS, select], by simp [enc3, keyS, select], ?_⟩
    rw [Den_le_s hd]; rfl
  have hs1 := Den_msort hd (reg := reg) (fun v => V.s (keyS v)) leV ((DS.trip 1 xs).map enc3) hc1 (by simp; omega)
    (fun a b h => DS.leS_tot (keyS a, 0, .n 0) (keyS b, 0, .n 0) h)
    (fun a b c h₁ h₂ => DS.leS_trans (keyS a, 0, .n 0) (keyS b, 0, .n 0) (keyS c, 0, .n 0) h₁ h₂)
  rw [DS.isort_map (le := DS.leS) enc3 (fun a b => rfl)] at hs1
  -- the last of each run of equal texts
  have hS1 : (DS.isort DS.leS (DS.trip 1 xs)).length = xs.length := by
    rw [(DS.isort_perm _).length_eq, hTlen]
  have hr := Den_runs_lasts hd (reg := reg) (fun v => V.s (keyS v)) (at0 1) (at0 2)
    ((DS.isort DS.leS (DS.trip 1 xs)).map enc3) (by simp [hS1]; omega)
    (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp [enc3, keyS, select])
    (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; simp [enc3, at0, select])
  rw [lastsL_map DS.sameS _ enc3 (fun a b => by simp [enc3, keyS, veq, DS.sameS]), List.map_map] at hr
  have he2 : ((fun x => V.q #[at0 1 x, at0 2 x]) ∘ enc3) = enc2 := by
    funext t; simp [enc3, enc2, at0]
  rw [he2] at hr
  -- sorted by position
  have hL2 : (DS.lastsL DS.sameS (DS.isort DS.leS (DS.trip 1 xs))).length ≤ xs.length := by
    rw [← hS1]; exact (DS.lastsL_sublist _).length_le
  have hc2 : Cmp (defs := defs) (reg := reg) (fun v => V.n (keyN v)) leNV
      ((DS.lastsL DS.sameS (DS.isort DS.leS (DS.trip 1 xs))).map enc2) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [enc2, keyN, select], by simp [enc2, keyN, select], ?_⟩
    rw [Den_le_n hd]; rfl
  have hs2 := Den_msort hd (reg := reg) (fun v => V.n (keyN v)) leNV
    ((DS.lastsL DS.sameS (DS.isort DS.leS (DS.trip 1 xs))).map enc2) hc2 (by simp; omega)
    (fun a b h => by simp [leNV] at h ⊢; omega)
    (fun a b c h₁ h₂ => by simp [leNV] at h₁ h₂ ⊢; omega)
  rw [DS.isort_map enc2 (fun a b => by simp [leNV, keyN, enc2, DS.leP] :
    ∀ a b, leNV (enc2 a) (enc2 b) = DS.leP (·.2.1) a b)] at hs2
  -- the members
  have h2 : ((DS.isort (DS.leP (·.2.1)) (DS.lastsL DS.sameS (DS.isort DS.leS (DS.trip 1 xs)))).map enc2).mapM
      (Den defs reg (.n 2)) = some ((dedupL xs).map Obj.toV) := by
    rw [← DS.dedup_sort xs, List.map_map]
    apply mapM_map_some
    intro t _
    simp [eN2, enc2]
  rw [Den_def defs reg hd.dedup_sorted, dedup_sorted_body]
  simp only [Obj.toV, toVL_eq]
  simp [eC hd.base, eS hd.base, compL, eId hd.base, Den_length_v hd, Den_iota hd xs.length hn]
  rw [Den_trans2 hd _ _ hz, Option.bind_some, eA hd.base, List.toList_toArray, hT, Option.map_some, Option.bind_some,
    hs1, Option.bind_some, hr, Option.bind_some, hs2, Option.bind_some, eA hd.base, List.toList_toArray, h2]
  rfl

end sorted

/-! ## theta:dedup_fold and theta:dedup -/

theorem mem_dedupL (x : Obj) : ∀ xs : List Obj, x ∈ dedupL xs ↔ x ∈ xs
  | [] => by simp [dedupL]
  | y :: ys => by
    have ih := mem_dedupL x ys
    simp only [dedupL]
    split
    · rename_i h
      obtain ⟨z, hz, hb⟩ := List.any_eq_true.mp h
      have := (DS.beq_iff y z).mp hb
      subst this
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ hz) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

theorem any_beq_dedupL (x : Obj) (xs : List Obj) : (dedupL xs).any (Obj.beq x) = xs.any (Obj.beq x) := by
  have key : ∀ l : List Obj, l.any (Obj.beq x) = true ↔ x ∈ l := by
    intro l
    simp [List.any_eq_true, DS.beq_iff]
  rw [Bool.eq_iff_iff, key, key, mem_dedupL]

theorem dedup_fold_body : L.«theta:dedup_fold» = lam% S(A("COMP"), S(A("INSERT"), S(A("COND"), A("theta:member"), N(2),
    A("apndl"))), A("theta:append_phi")) := rfl
theorem dedup_body : L.«theta:dedup» = lam% S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), A("length"), K(N(64)))),
    A("theta:dedup_fold"), A("theta:dedup_sorted")) := rfl

section dedup
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem insL_fold : ∀ xs : List Obj,
    insL (Den defs reg) (lam% S(A("COND"), A("theta:member"), N(2), A("apndl"))) ((xs.map Obj.toV) ++ [.q #[]]) =
      some (Obj.q (dedupL xs)).toV
  | [] => rfl
  | x :: xs => by
    have ih := insL_fold xs
    obtain ⟨z, zs, hz⟩ : ∃ z zs, (xs.map Obj.toV) ++ [V.q #[]] = z :: zs := by
      cases xs <;> exact ⟨_, _, rfl⟩
    rw [List.map_cons, List.cons_append, hz, insL, ← hz, ih, Option.bind_some]
    show Den defs reg _ (Obj.q [x, .q (dedupL xs)]).toV = _
    rw [eIf hd.base, Den_member hd.toCoreDefs, Option.bind_some, any_beq_dedupL]
    cases hb : xs.any (Obj.beq x)
    · simp only [toV_tv, isT_tv, Bool.false_eq_true, ite_false]
      rw [Den_apndl hd.toCoreDefs]
      simp [dedupL, hb]
    · simp only [toV_tv, isT_tv, ite_true]
      rw [eN]
      simp [dedupL, hb, select]

/-- theta:dedup_fold: each member once, at its last place, for any list. -/
theorem Den_dedup_fold (xs : List Obj) :
    Den defs reg (.s "theta:dedup_fold") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV := by
  rw [Den_def defs reg hd.dedup_fold, dedup_fold_body, Den_comp2 hd.base, toV_q, Den_append_phi hd.toCoreDefs,
    Option.bind_some]
  exact (Den_insert defs reg hd.insert _ _).trans (insL_fold hd xs)

/-- theta:dedup answers the core's dedup on every list the mu can count: for xs.length < 2^63 - 1, the bound
DedupSpec needs and, as the module doc shows, cannot do without. -/
theorem Den_dedup (xs : List Obj) (hn : xs.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:dedup") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV := by
  rw [Den_def defs reg hd.dedup, dedup_body, eIf hd.base]
  have hc : Den defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), A("length"), K(N(64))))) (Obj.q xs).toV =
      some (Mu.tv (decide ((xs.length : Int) ≤ 64))) := by
    rw [toV_q]
    simp [eC hd.base, eS hd.base, eK hd.base, compL, Den_length_v hd, Den_le_n hd]
  rw [hc, Option.bind_some]
  by_cases h : (xs.length : Int) ≤ 64
  · simp only [h, decide_true, isT_tv, ite_true]
    exact Den_dedup_fold hd xs
  · simp only [h, decide_false, isT_tv, Bool.false_eq_true, ite_false]
    exact Den_dedup_sorted hd xs hn

end dedup

/-! ## Past the bound: no answer -/

theorem MAX_eq : MAX = 9223372036854775807 := by decide

section past
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_plus_over (a b : Int) (h : a + b > MAX) : Den defs reg (.s "+") (.q #[.n a, .n b]) = none := by
  rw [eP hd.plus (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h))]
  rfl

/-- theta:iota's loop, counting toward 2^63 - 1, fails at the count past it. -/
theorem iota_loop_over : ∀ (m c : Nat) (acc : List V), c + m = 9223372036854775807 →
    Den defs reg (.q #[.s "WHILE", iotaP, iotaG]) (.q #[.n 9223372036854775807, .n c, .q acc.toArray]) = none
  | 0, c, acc, hm => by
    have hc : (c : Int) ≤ 9223372036854775807 := by omega
    have hplus : Den defs reg (.s "+") (.q #[.n c, .n 1]) = none :=
      Den_plus_over hd _ _ (by rw [MAX_eq]; omega)
    rw [eW hd.while_]
    simp [iotaP, iotaG, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_le_n hd, hc, isT_tv, hplus]
  | m + 1, c, acc, hm => by
    have hc : (c : Int) ≤ 9223372036854775807 := by omega
    have hplus : Den defs reg (.s "+") (.q #[.n c, .n 1]) = some (.n ((c + 1 : Nat) : Int)) := by
      rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by rw [MAX_eq]; omega)]; simp
    rw [W_step hd.while_ (b := Mu.tv true) (y := .q #[.n 9223372036854775807, .n (c + 1 : Nat),
      .q (acc ++ [V.n c]).toArray])]
    · exact iota_loop_over m (c + 1) _ (by omega)
    · simp [iotaP, eC hd.base, eS hd.base, compL, eN, select, Den_le_n hd, hc]
    · rfl
    · simp [iotaG, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, hplus, Den_apndr' hd]

/-- theta:iota has no answer at 2^63 - 1: its count would pass the mu's largest number. -/
theorem Den_iota_over : Den defs reg (.s "theta:iota") (.n 9223372036854775807) = none := by
  rw [Den_def defs reg hd.iota, iota_body]
  have := iota_loop_over hd (reg := reg) 9223372036854775806 1 [] rfl
  simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
  intro a ha
  simp at this
  rw [this] at ha
  cases ha

/-- theta:dedup has no answer on a list of 2^63 - 1 members. -/
theorem Den_dedup_over (xs : List Obj) (h : xs.length = 9223372036854775807) :
    Den defs reg (.s "theta:dedup") (Obj.q xs).toV = none := by
  rw [Den_def defs reg hd.dedup, dedup_body, eIf hd.base]
  have hc : Den defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), A("length"), K(N(64))))) (Obj.q xs).toV =
      some (Mu.tv false) := by
    rw [toV_q]
    simp [eC hd.base, eS hd.base, eK hd.base, compL, Den_length_v hd, Den_le_n hd, h]
  rw [hc, Option.bind_some]
  simp only [isT_tv, Bool.false_eq_true, ite_false]
  rw [Den_def defs reg hd.dedup_sorted, dedup_sorted_body, toV_q]
  have hi := Den_iota_over hd (reg := reg)
  simp [eC hd.base, eS hd.base, compL, eId hd.base, Den_length_v hd, h, hi]

/-- DedupSpec, unbounded, is false: theta:dedup answers nothing on a list of 2^63 - 1 members. -/
theorem not_dedupSpec : ¬ DedupSpec defs reg := by
  intro hs
  obtain ⟨xs, hxs⟩ : ∃ xs : List Obj, xs.length = 9223372036854775807 :=
    ⟨List.replicate 9223372036854775807 (.n 0), List.length_replicate⟩
  have := hs xs
  rw [Den_dedup_over hd xs hxs] at this
  cases this

end past

/-! ## The verdict over a relation, needing only that the mu can count it -/

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with h
    subst h
    simp [mapM_some_length f xs zs hz]

theorem dedupL_length_le : ∀ xs : List Obj, (dedupL xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have := dedupL_length_le xs
    simp only [dedupL]
    split <;> simp <;> omega

section ucr
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

/-- The verdict over a fact type's relation under the mu, for a relation of fewer than 2^63 - 1 facts: theta:dedup is
applied to the relation and to its keys, neither longer than it, so Den_dedup answers for both. -/
theorem compileUCr_mu_small (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Den defs reg (compileUCr ks).toV (relObj (ofType P ft)).toV = some (tv (ucSpec P ft ks).isEmpty).toV := by
  have he := compileUCr_correct P ft ks h
  generalize tv (ucSpec P ft ks).isEmpty = w at he ⊢
  generalize ofType P ft = R at he hR ⊢
  have hkf := keyForm_noDedup ks
  rw [compileUCr] at he ⊢
  generalize keyForm ks = kf at hkf he ⊢
  rw [verdictF, evF_comp, evF_prim, relObj, prim_dedup, Option.bind_some, evF_comp] at he
  have hDlen : (dedupL (R.map row)).length ≤ R.length := by
    have := dedupL_length_le (R.map row); simpa using this
  obtain ⟨u, hu, heq⟩ := Option.bind_eq_some_iff.mp he
  rw [evF_pair] at hu
  obtain ⟨b, hb, hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨l, hl, hu⟩ := Option.bind_eq_some_iff.mp hu
  injection hu with hu
  subst hu
  rw [evF_comp] at hb
  obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [evF_comp] at hc
  obtain ⟨K, hK, hc⟩ := Option.bind_eq_some_iff.mp hc
  have hK0 := hK
  rw [evF_alpha] at hK
  obtain ⟨ks', hks', hK⟩ := Option.map_eq_some_iff.mp hK
  subst hK
  have hlen := mapM_some_length _ _ _ hks'
  rw [evF_prim, prim_dedup] at hc
  injection hc with hc
  subst hc
  have hA := bridge (reg := reg) hd.toCoreDefs (.alpha kf) (fun hu => by simp [Form.usesDedup, hkf] at hu) _ _ hK0
  have hL1 := bridge (reg := reg) hd.toCoreDefs (.prim "length") (fun hu => by simp [Form.usesDedup] at hu) _ _ hb
  have hL2 := bridge (reg := reg) hd.toCoreDefs (.prim "length") (fun hu => by simp [Form.usesDedup] at hu) _ _ hl
  have hE := bridge (reg := reg) hd.toCoreDefs (.prim "eq") (fun hu => by simp [Form.usesDedup] at hu) _ _ heq
  have hd1 := Den_dedup hd (reg := reg) (R.map row) (by simp; omega)
  have hd2 := Den_dedup hd (reg := reg) ks' (by omega)
  simp only [verdictF, Form.toV, relObj] at hA hL1 hL2 hE ⊢
  rw [show primName "dedup" = "theta:dedup" from rfl, Den_comp2 hd.base, hd1, Option.bind_some, Den_comp2 hd.base,
    show V.q #[V.s "CONS", _, _] = form "CONS" [_, _] from rfl, Den_cons reg hd.base]
  simp only [List.mapM_cons, List.mapM_nil, Den_comp2 hd.base, hA, Option.bind_some, hd2, hL1, hL2]
  simp only [toV_q, List.map_cons, List.map_nil] at hE
  simpa using hE

end ucr

/-! ## A table with theta:dedup -/

/-- coreTable with theta:dedup and the definitions it calls, read from lambda/base: it meets DedupDefs
(dedupTable_defs), so Den_dedup and compileUCr_mu_small hold of it. -/
def dedupTable : Defs :=
  coreTable |>.insert "theta:iota" L.«theta:iota» |>.insert "theta:last" L.«theta:last»
    |>.insert "theta:push" L.«theta:push» |>.insert "theta:push_close" L.«theta:push_close»
    |>.insert "theta:pushed" L.«theta:pushed» |>.insert "theta:drop" L.«theta:drop»
    |>.insert "rmap:merge" L.«rmap:merge» |>.insert "rmap:mg_more" L.«rmap:mg_more»
    |>.insert "rmap:mg_step" L.«rmap:mg_step» |>.insert "rmap:mg_end" L.«rmap:mg_end»
    |>.insert "rmap:msort" L.«rmap:msort» |>.insert "rmap:mpass" L.«rmap:mpass»
    |>.insert "rmap:mp_more" L.«rmap:mp_more» |>.insert "rmap:mp_step" L.«rmap:mp_step»
    |>.insert "rmap:mp_end" L.«rmap:mp_end» |>.insert "rmap:runs" L.«rmap:runs»
    |>.insert "rmap:rv_flags" L.«rmap:rv_flags» |>.insert "rmap:rv_starts" L.«rmap:rv_starts»
    |>.insert "rmap:rv_cut" L.«rmap:rv_cut» |>.insert "rmap:rv_run" L.«rmap:rv_run»
    |>.insert "rmap:vtext" L.«rmap:vtext» |>.insert "system:isnum" L.«system:isnum»
    |>.insert "theta:dedup" L.«theta:dedup» |>.insert "theta:dedup_fold" L.«theta:dedup_fold»
    |>.insert "theta:dedup_sorted" L.«theta:dedup_sorted»

theorem dedupTable_defs : DedupDefs dedupTable := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dedupTable, coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- theta:dedup, run by lambda's own evaluator over lambda/base's definitions. -/
theorem dedup_lambda (reg : Reg) (xs : List Obj) (hn : xs.length < 2 ^ 63 - 1) :
    Den dedupTable reg (.s "theta:dedup") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV :=
  Den_dedup dedupTable_defs xs hn

/-- The verdict over a relation, run by lambda's own evaluator over lambda/base's definitions. -/
theorem compileUCr_lambda (reg : Reg) (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Den dedupTable reg (compileUCr ks).toV (relObj (ofType P ft)).toV = some (tv (ucSpec P ft ks).isEmpty).toV :=
  compileUCr_mu_small dedupTable_defs P ft ks h hR

end Core
