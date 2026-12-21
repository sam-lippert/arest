import LambdaHost.Core.HistoryBounds
import LambdaHost.Core.RepairCorrect
import LambdaHost.Core.GuardAgreement
import LambdaHost.Core.ProcessDeadline

namespace Core
open Mu Algebra
open Serve.CellRead

/-- Bound a list of charges with a separate cap on its length and
each element. Times may vary between otherwise identical operations. -/
theorem charges_le (xs : List Nat) {n cap : Nat} (hn : xs.length ≤ n) (hx : ∀ x ∈ xs, x ≤ cap) :
    xs.sum ≤ n * cap := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right cap hn)
  clear hn
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => hx y (by simp [hy])) (hx x (by simp))

/-- The signed repair program is generated from the schema and heads
selected by the write. With an adequate stack it completes under its
calculated step budget, including duplicate inputs and the empty case. -/
def RepairRuns (reg : Reg) (S : CSchema) : Prop :=
  ∀ (defs : Defs) (pk : String → Obj → Nat), BaseDefs defs → KeyedSteps defs reg pk →
  ∀ (roots : List String) (edits : List Fact) (H : List String) (s : List Fact),
    (∀ f ∈ edits, f.1 ∈ roots) →
    evF (.comp (.prim "dedup") (tblReadsF (repairPlan S roots).impact)) (popObj edits) = some (atoms H) →
    answersA (repairStrata H (strataA S)) s = true →
    ImpactClosed S H ∧ ∃ k depth, k ≤ repairCost (psCore pk) S H s ∧
      ∀ budget ≥ repairCost (psCore pk) S H s, ∀ d ≥ depth,
        Steps.evB defs reg budget d (repairModelV S) (Obj.q [popObj s, atoms H]).toV 0 =
          .ok ((popObj (closeStrataA (repairStrata H (strataA S)) s)).toV, k)

/-- The computation uses the same impact table as the served change. -/
theorem repairRuns (reg : Reg) {S : CSchema} (wf : WF S) : RepairRuns reg S := by
  intro defs pk hd hk roots edits H s covered read answers
  have closed := impactClosed_plan S roots edits H covered read
  obtain ⟨k,run,le⟩ := repairModelV_steps hd (primSteps_core hd hk) S H s closed
    (fun a ha => (wf.2 a ha).1) answers
  obtain ⟨depth,enough⟩ := run.mono
  refine ⟨closed,k,depth,le,fun B hB d hd' => Steps.budget_complete _ _ _ _ _ _ _ _ ?_ (Nat.le_trans le hB)⟩
  have h := enough d hd'
  simp only [Steps.runO, Steps.run] at h
  exact toOption_eq_some.mp h

/-- A filing check looks up the declared instance role, then compares
the complete fact, including the object type, in that subject's reply. -/
theorem filing_checked (ik x : String) (tail : List String) (db : Obj) (rows : List Fact) :
    let f : Fact := (ik, x :: tail)
    let input := Obj.q [db, f.obj]
    evF (Serve.membershipProbeF ik) input = some (.q [.q [roleObj (ik, 1), .a x]]) ∧
    evF (Serve.missingMembershipF (.const (popObj rows))) input = some (tv (decide (f ∉ rows))) := by
  intro f input
  refine ⟨rfl, ?_⟩
  have hs : evF (.sel 2) input = some f.obj := rfl
  rw [Serve.missingMembershipF, evF_comp, evF_comp, evF_pair, hs, Option.bind_some, evF_const,
    Option.bind_some, Option.bind_some, evF_prim, popObj, prim_member, any_beq_emb _ obj_beq_eq,
    Option.bind_some, evF_prim, prim_not]
  by_cases h : f ∈ rows <;> simp [h]

/-- Suppressing the membership root for an additive edit preserves
the population and the inputs to every reconstruction. -/
theorem retained_memberships (ik : String) (old filed : List Fact)
    (known : ∀ f ∈ sliceOf filed ik, f ∈ old) :
    Same (old ++ filed) (old ++ filed.filter (fun f => f.1 != ik)) := by
  intro f
  simp only [List.mem_append, List.mem_filter, bne_iff_ne]
  by_cases h : f.1 = ik
  · have hm : f ∈ filed → f ∈ old := fun hf => known f (by simp [sliceOf, hf, h])
    exact ⟨fun hi => Or.inl (hi.elim id hm), fun hi => hi.imp_right And.left⟩
  · simp [h]

/-- A signed edit that restores every membership it can remove, and
introduces none that were absent, preserves the whole membership slice.
Lost support may include any subset of the old rows filed by the drops. -/
theorem restored_memberships (ik : String) (old lost added : List Fact)
    (known : ∀ f ∈ sliceOf added ik, f ∈ old)
    (restored : ∀ f ∈ sliceOf lost ik, f ∈ added) :
    Same (sliceOf ((old.filter fun f => !lost.contains f) ++ added) ik) (sliceOf old ik) := by
  intro f
  simp [sliceOf] at *
  grind

/-- A withdrawal can remove a reference directly or by loss of its
last dependent witness. The test is conservative over all requested
withdrawals. An explicitly withdrawn independent reference still counts. -/
theorem surviving_filings (ik : String) (independent : List String)
    (old drops filings unsupported added : List Fact)
    (known : ∀ f ∈ sliceOf added ik, f ∈ old)
    (actual : ∀ f ∈ unsupported, f ∈ filings ∧ f.2[1]? ∉ independent.map some)
    (restored : ∀ f ∈ sliceOf drops ik ++ filings.filter
      (fun f => !((independent.map some).contains f.2[1]?)), f ∈ added) :
    Same (sliceOf ((old.filter fun f => !(drops ++ unsupported).contains f) ++ added) ik)
      (sliceOf old ik) := by
  apply restored_memberships _ _ _ _ known
  intro f hf
  obtain ⟨mem, key⟩ := List.mem_filter.mp hf
  apply restored f
  rcases List.mem_append.mp mem with direct | inferred
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨direct, key⟩)
  · have h := actual f inferred
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨h.1, by simp [h.2]⟩)

/-- The served difference indexes the whole fact. Two memberships with
the same identifier but different types remain distinct. -/
theorem serve_difference (xs ys : List Obj) (size : ys.length < 2^62) :
    evF Serve.diffF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  let entry := fun y => Obj.q [y, y]
  obtain ⟨ix, keyed, look⟩ := Keyed.keyed_find (ys.map entry) (by
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, rfl⟩) (by simpa)
  let pred := Form.comp (.prim "not") (.prim "theta:has_key")
  have hp (x : Obj) : evF pred (.q [x, ix]) = some (tv !(ys.any (Obj.beq x))) := by
    have same : ((ys.map entry).any fun r => Obj.beq (Keyed.headO r) x) = ys.any (Obj.beq x) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_map, List.any_eq_true, entry, Keyed.headO, DS.beq_iff]
    unfold pred
    rw [evF_comp, evF_prim, JoinForm.prim_hasKey, (look x).2,
        same, Option.bind_some, evF_prim, prim_not]
  have pairs : ys.mapM (evF (.pair (.prim "id") (.prim "id"))) = some (ys.map entry) :=
    mapM_some _ _ _ (by intros; rfl)
  have first : evF (.sel 1) (.q [.q xs, .q ys]) = some (.q xs) := rfl
  have second : evF (.sel 2) (.q [.q xs, .q ys]) = some (.q ys) := rfl
  unfold pred at hp
  simp only [Serve.diffF, first, Option.bind_some, evF_comp, evF_pair, evF_const, second,
    evF_alpha, pairs, Option.map_some, evF_prim, Agg.prim_keyedP, keyed, prim_distr]
  rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [hp]
      rfl), Option.bind_some, evF_alpha, List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun x => Obj.q [x, ix]) id]
  · simp only [List.map_id, except, Option.map_some]
    congr 2
    exact List.filter_congr fun x _ => by simp only [Function.comp, hp, holds_tv]
  · intro x _
    rfl

private theorem dedup_restored (xs ys : List Obj) (p q : Obj → Bool)
    (agree : ∀ x, x ∉ ys → p x = q x) :
    dedupL (xs.filter p ++ ys) = dedupL (xs.filter q ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases restored : x ∈ ys
    · have skip (zs : List Obj) : dedupL (x :: zs ++ ys) = dedupL (zs ++ ys) := by
        have any : (zs ++ ys).any (Obj.beq x) := List.any_eq_true.mpr
          ⟨x, List.mem_append_right _ restored, (DS.beq_iff _ _).mpr rfl⟩
        simp only [List.cons_append, dedupL, any, ↓reduceIte]
      split <;> split <;> simp only [skip, ih]
    · rw [agree x restored]
      split
      · simp only [List.cons_append, dedupL]
        rw [← any_beq_dedupL x (xs.filter p ++ ys), ih, any_beq_dedupL]
      · exact ih

/-- Reverse probes need only agree on memberships still at risk.
Filtering the supporting population preserves the exact list after
last-occurrence deduplication, including order and repeated additions. -/
theorem residual_filings (prior dropped added full focused : List Obj)
    (agree : ∀ f ∈ except dropped added, f ∈ full ↔ f ∈ focused) :
    dedupL (except prior (except dropped full) ++ added) =
    dedupL (except prior (except (except dropped added) focused) ++ added) := by
  apply dedup_restored
  intro x hx
  have same : x ∈ except dropped full ↔ x ∈ except (except dropped added) focused := by
    rw [mem_except, mem_except, mem_except]
    by_cases h : x ∈ dropped
    · simp [h, hx, agree x (mem_except.mpr ⟨h, hx⟩)]
    · simp [h]
  have any (xs : List Obj) : xs.any (Obj.beq x) = true ↔ x ∈ xs := by
    simp [List.any_eq_true, DS.beq_iff]
  exact congrArg (!·) (Bool.eq_iff_iff.mpr ((any _).trans (same.trans (any _).symm)))

/-- When every withdrawn filing is in the additions, evaluation
finishes without a registration for the database or role reader. -/
theorem no_filing_lookup (A : Serve.App) (db removed : Obj) (dropped added : List Obj)
    (inferred : evF (Serve.inferredF A) removed = some (.q dropped))
    (restored : ∀ f ∈ dropped, f ∈ added) (size : added.length < 2^62) :
    evF (Serve.lostFilingsF A) (.q [db, removed, .q added]) = some (.q []) := by
  let x := Obj.q [db, removed, .q added]
  let pending := Form.comp Serve.diffF (.pair (.comp (Serve.inferredF A) (.sel 2)) (.sel 3))
  have diff : except dropped added = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨lost, absent⟩ := mem_except.mp hy
    exact absent (restored y lost)
  have one : evF (.sel 1) x = some db := rfl
  have two : evF (.sel 2) x = some removed := rfl
  have three : evF (.sel 3) x = some (.q added) := rfl
  have empty : evF pending x = some (.q []) := by
    unfold pending
    rw [evF_comp, evF_pair, evF_comp, two, Option.bind_some, inferred, Option.bind_some, three,
        Option.bind_some, Option.bind_some, serve_difference _ _ size, diff]
  rw [Serve.lostFilingsF, evF_comp]
  change (evF (listF [.sel 1, .sel 2, pending]) x).bind _ = _
  rw [evF_listF, List.mapM_cons, one, List.mapM_cons, two, List.mapM_cons, empty]
  rfl

/-- An isolated input has one actual, addressable role shared by
every uniqueness constraint. Any conflicting tuple must be visible
through that role, including for updates changing the determinant. -/
structure IsolatedInput (A : Serve.App) (k : String) (i : Nat) : Prop where
  mapped : k ∈ A.names ∧ ∃ n, (k,n) ∈ A.P ∧ (A.fts.lookup k).any (·.length == n) ∧ 0 < i ∧ i ≤ n
  ordinary : k ∉ Serve.eventKeys A.ms ∧ k ∉ [A.ik, A.cur, A.passed, Serve.Guard.attaches, Serve.Guard.references]
  unused : k ∉ Serve.nonKeyReads A
  conflict : ∀ span, (k,span) ∈ A.S.ucs → ∀ x y : List String, key span x = key span y →
    x[i-1]?.getD "" = y[i-1]?.getD ""

theorem isolated_input (A : Serve.App) (k : String) (i : Nat)
    (chosen : (k,i) ∈ Serve.isolatedInputs A) : IsolatedInput A k i := by
  obtain ⟨⟨ft,n⟩, place, selected⟩ := List.mem_filterMap.mp chosen
  dsimp only at selected
  split at selected
  · rename_i guard
    obtain ⟨j, found, equal⟩ := Option.map_eq_some_iff.mp selected
    cases equal
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at guard
    have separate : k ∉ Serve.nonKeyReads A ++ Serve.eventKeys A.ms ++
        [A.ik, A.cur, A.passed, Serve.Guard.attaches, Serve.Guard.references] := by simpa using guard.2
    simp only [List.mem_append, not_or] at separate
    refine ⟨⟨?_, n, place, guard.1.2, Nat.succ_pos j, bound⟩, ?_, ?_, ?_⟩
    · simpa using guard.1.1
    · exact ⟨separate.1.2, separate.2⟩
    · exact separate.1.1
    · intro span h x y eq
      have spans := List.find?_some found
      have contains := List.all_eq_true.mp spans (_, span) h
      have pos : j ∈ span := by simpa using contains
      exact List.map_inj_left.mp eq _ pos
  · cases selected

/-- Every possible uniqueness conflict for a subject-local event is
visible at the trigger role. This also covers keys spanning many roles
and several distinct keys on the same event. -/
theorem event_conflict (A : Serve.App) (k : String) (i : Nat) (span : List Nat)
    (x y : List String) (localEvent : (k, i) ∈ Serve.isolatedEvents A)
    (uc : (k, span) ∈ A.S.ucs) (same : key span x = key span y) :
    x[i-1]?.getD "" = y[i-1]?.getD "" := by
  have all := (Bool.and_eq_true _ _).mp (List.mem_filter.mp localEvent).2
  have contains := List.all_eq_true.mp all.2 (k, span) uc
  have position : i - 1 ∈ span := by simpa using contains
  exact List.map_inj_left.mp same _ position

/-- Every possible uniqueness conflict on a participation witness has
the same value at the very role used by the generated subject probe. -/
theorem participationConflict (A : Serve.App) (k : String) (i : Nat) (span : List Nat)
    (x y : List String) (localRole : (k, i) ∈ Serve.participationRoles A)
    (uc : (k, span) ∈ A.S.ucs) (same : key span x = key span y) :
    x[i-1]?.getD "" = y[i-1]?.getD "" := by
  have all := (Bool.and_eq_true _ _).mp (List.mem_filter.mp localRole).2
  have contains := List.all_eq_true.mp all.2 (k, span) uc
  have position : i - 1 ∈ span := by simpa using contains
  exact List.map_inj_left.mp same _ position

/-- When no requested producer needs a fixed lookup and the other
relations supply no reverse witnesses, only changed endpoints can be
queried, independently of other subjects in the store. -/
theorem endpoint_reads (s : CellScope) (p : Repair) (db : Obj) (ns : List String)
    (C D P : List Fact) (other last : List Obj)
    (r : Read s p db ns C D P [] other last) (hw : wide s p C D = false)
    (hn : s.needed ns = []) (hs : Serve.CellRead.players s.supports P = []) :
    fixed s ns = [] ∧ last = cross ((selected s ns).map roleObj) (dedupL (Serve.CellRead.players s.endpoints C)) := by
  rw [r.bound_requests hw]
  have hl : Serve.CellRead.players s.bound [] = [] := by simp [Serve.CellRead.players, sliceOf]
  simp [fixed, hn, requests, ids, hl, hs]

/-- At most one membership check per filed fact, plus the cell and
history reads over the same changes. -/
def changeQueryBound (A : Serve.App) (names changes tableRows roleRows : Nat) :=
  let n := (Serve.triggers A).length
  changes + staticBound (Serve.cellScope A) names changes tableRows roleRows + n * ((1 + n) * changes)

/-- Lookup and signed closure costs. The first factor depends only
on input capacities. The second is calculated on the repair input.
Use a maximum over admitted inputs for a static budget. Other work
(including preparation, validation, SQL commit and effects) must be
charged separately. -/
def loadRepairNs (A : Serve.App) (names changes tableRows roleRows readNs steps stepNs : Nat) :=
  changeQueryBound A names changes tableRows roleRows * readNs + steps * stepNs

def LoadRepairBound (reg : Reg) (S : CSchema) : Prop :=
  ∀ (defs : Defs) (pk : String → Obj → Nat), BaseDefs defs → KeyedSteps defs reg pk →
  ∀ (roots : List String) (edits : List Fact) (H : List String) (initial : List Fact),
    (∀ f ∈ edits, f.1 ∈ roots) →
    evF (.comp (.prim "dedup") (tblReadsF (repairPlan S roots).impact)) (popObj edits) = some (atoms H) →
    answersA (repairStrata H (strataA S)) initial = true →
  ∀ (A : Serve.App) db ns C D P L other last,
    let scope := Serve.cellScope A
    Read scope (repairPlan S roots) db ns C D P L other last →
  ∀ filed old x history, evF filed x = some (popObj C) →
    evF (Serve.historyProbesF A filed old) x = some (.q history) →
  ∀ (names changes tableRows roleRows readNs stepNs : Nat), ns.length ≤ names → C.length ≤ changes →
    (wide scope (repairPlan S roots) C D = false → ∃ bs : List (List Obj),
      bs.length = other.length ∧ (∀ xs ∈ bs, xs.length ≤ tableRows) ∧ bs.flatten = P.map Fact.obj) →
    (wide scope (repairPlan S roots) C D = false → ∃ bs : List (List Obj),
      bs.length = (fixed scope ns).length ∧ (∀ xs ∈ bs, xs.length ≤ roleRows) ∧
        evF collectF (.q (bs.map Obj.q)) = some (popObj L)) →
  ∀ (lookup compute : List Nat) (v : V),
    lookup.length ≤ (sliceOf C A.ik).length + count scope (repairPlan S roots) ns C D other last + history.length →
    (∀ t ∈ lookup, t ≤ readNs) → (∀ t ∈ compute, t ≤ stepNs) →
    Steps.Steps defs reg (repairModelV S) (Obj.q [popObj initial, atoms H]).toV v compute.length →
    lookup.sum + compute.sum ≤
      loadRepairNs A names changes tableRows roleRows readNs (repairCost (psCore pk) S H initial) stepNs

theorem loadRepairBound (reg : Reg) {S : CSchema} (wf : WF S) : LoadRepairBound reg S := by
  intro defs pk hd hk roots edits H s covered read answers A db ns C D P L other last scope queries
    filed old x history hf hh
    names changes tableRows roleRows readNs stepNs hn hc hp hl lookup compute v hq ht hw exec
  have prior := Serve.historyProbes_bound hf hh
  have probes : lookup.length ≤ changeQueryBound A names changes tableRows roleRows :=
    Nat.le_trans hq (Nat.add_le_add (Nat.add_le_add
      (Nat.le_trans (List.length_filter_le _ _) hc) (queries.batch_bound hn hc hp hl))
      (Nat.le_trans prior (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))))
  obtain ⟨k,hk',cost⟩ := repairModelV_steps hd (primSteps_core hd hk) S H s
    (impactClosed_plan S roots edits H covered read) (fun a ha => (wf.2 a ha).1) answers
  have hlen := (exec.unique hk').2
  exact Nat.add_le_add (charges_le lookup probes ht)
    (charges_le compute (show compute.length ≤ _ from hlen.symm ▸ cost) hw)

open Deadline.Uefi

/-- Bound dispatch, header processing, and recycling for a bounded
list of transmits. Other network work is outside this interval. -/
structure DispatchBounds (reg : Reg) : Prop where
  one : ∀ defs p l r t, check defs reg p l r = some t → Completes defs reg p l r t
  process : ∀ defs p l m P cases start n t,
    processNs defs reg p l m P cases start n = some t →
    ProcessBound defs reg p l m P cases start n t
  deadline : ∀ defs p l m P cases start n t,
    meetsDeadline defs reg p l m P cases start n t = true →
    ProcessBound defs reg p l m P cases start n t
  transmit : ∀ defs p q l r t v w a b attempts perPoll cap,
    check defs reg p l r = some t → Deadline.Uefi.Covers p q → Dispatch defs reg q l r v w a b →
    List.length attempts ≤ cap →
    elapsed q a b + recycleNs perPoll attempts ≤ t + cap * (UefiWire.recycleCap * perPoll)
  tight : UefiWire.recycleCalls true (fun _ => .busy) = UefiWire.recycleCap
  connection : ∀ events, UefiWire.Bounded (UefiWire.run events)
  header : ∀ defs p q l r t v w a b events byteNs windowNs,
    check defs reg p l r = some t → Deadline.Uefi.Covers p q → Dispatch defs reg q l r v w a b →
    headerNs (UefiWire.run events) byteNs windowNs (elapsed q a b) ≤
      UefiWire.headerCap * byteNs + (UefiWire.headerCap - 3) * windowNs + t

theorem dispatchBounds (reg : Reg) : DispatchBounds reg where
  one := fun _ _ _ _ _ h => check_sound h
  process := fun _ _ _ _ _ _ _ _ _ h => process_sound h
  deadline := fun _ _ _ _ _ _ _ _ _ h => meetsDeadline_sound h
  transmit := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hc exe len =>
    Nat.add_le_add (dispatch_bound h hc exe)
      (Nat.le_trans (recycle_bound _ _) (Nat.mul_le_mul_right _ len))
  tight := UefiWire.recycle_tight
  connection := UefiWire.connection_bound
  header := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hc exe => header_bound h hc exe _ _ _

/-- Reusing other players' rows is valid for fixed machine definitions.
The round bound uses the population entering each stratum after its
aggregate step, including all retained support rows. -/
structure WriteBounds (reg : Reg) : Prop where
  histories : ∀ ik ms r x P,
    evF (Serve.historyMatchF ik ms) (.q [.q [roleObj r, .a x], popObj P]) =
      some (tv (Serve.historyMatch ik ms r x P))
  isolated : ∀ A k i, (k,i) ∈ Serve.isolatedInputs A → IsolatedInput A k i
  participant : ∀ A k i span x y, (k,i) ∈ Serve.participationRoles A → (k,span) ∈ A.S.ucs →
    key span x = key span y → x[i-1]?.getD "" = y[i-1]?.getD ""
  guards : Serve.Guard.Agreement
  support : ∀ S roots k, k ∈ roots → RepairSupport S roots k
  loader : ∀ s p, Serve.loadCellsF s p = Serve.CellRead.loader s p
  packedRead : Serve.CellRead.Packed
  filing : ∀ ik x tail db rows,
    let f : Fact := (ik, x :: tail)
    let input := Obj.q [db, f.obj]
    evF (Serve.membershipProbeF ik) input = some (.q [.q [roleObj (ik, 1), .a x]]) ∧
    evF (Serve.missingMembershipF (.const (popObj rows))) input = some (tv (decide (f ∉ rows)))
  retained : ∀ ik old filed, (∀ f ∈ sliceOf filed ik, f ∈ old) →
    Same (old ++ filed) (old ++ filed.filter (fun f => f.1 != ik))
  restored : ∀ ik old lost added, (∀ f ∈ sliceOf added ik, f ∈ old) →
    (∀ f ∈ sliceOf lost ik, f ∈ added) →
    Same (sliceOf ((old.filter fun f => !lost.contains f) ++ added) ik) (sliceOf old ik)
  surviving : ∀ ik (independent : List String) (old drops filings unsupported added : List Fact),
    (∀ f ∈ sliceOf added ik, f ∈ old) →
    (∀ f ∈ unsupported, f ∈ filings ∧ f.2[1]? ∉ independent.map some) →
    (∀ f ∈ sliceOf drops ik ++ filings.filter
      (fun f => !((independent.map some).contains f.2[1]?)), f ∈ added) →
    Same (sliceOf ((old.filter fun f => !(drops ++ unsupported).contains f) ++ added) ik)
      (sliceOf old ik)
  residual : ∀ prior dropped added full focused,
    (∀ f ∈ except dropped added, f ∈ full ↔ f ∈ focused) →
    dedupL (except prior (except dropped full) ++ added) =
    dedupL (except prior (except (except dropped added) focused) ++ added)
  noLookup : ∀ A db removed dropped added,
    evF (Serve.inferredF A) removed = some (.q dropped) →
    (∀ f ∈ dropped, f ∈ added) → added.length < 2^62 →
    evF (Serve.lostFilingsF A) (.q [db, removed, .q added]) = some (.q [])
  reverse : ∀ s ns, evF (Serve.fixedProbesF s s.literals) (popObj (typeFacts ns)) = some (.q (fixed s ns))
  owners : ∀ (s : CellScope) ns l, l ∈ s.needed ns ↔ l ∈ s.literals ∧ ∃ k ∈ ns, k ∈ s.owners l
  conflict : ∀ A k i span x y, (k, i) ∈ Serve.isolatedEvents A →
    (k, span) ∈ A.S.ucs → key span x = key span y → x[i-1]?.getD "" = y[i-1]?.getD ""
  endpoints : ∀ s p db ns C D P other last, Read s p db ns C D P [] other last →
    wide s p C D = false → s.needed ns = [] → Serve.CellRead.players s.supports P = [] →
    fixed s ns = [] ∧ last = cross ((selected s ns).map roleObj) (dedupL (Serve.CellRead.players s.endpoints C))
  roles : ∀ ix, Serve.readRolesF ix = roleReader ix
  reclose : ∀ Q S, readC? Q = some S → RepairRuns reg S ∧ LoadRepairBound reg S
  stratum : ∀ R H, Signed.Closed R H → Join.DeniedFixed R → ∀ P Q,
    Same (stableRows H P) (stableRows H Q) →
    Same (closeSpec (repairRules H R) (Q ++ stableRows H (closeSpec R P))) (closeSpec R Q)
  rounds : ∀ R H (s : List Fact) rows arity, s.length ≤ rows → (∀ f ∈ s, f.2.length ≤ arity) →
    roundsUB (repairRules H R) s ≤ repairRoundCap R H rows arity
  subject : ∀ ik cur passed x ms P Q,
    (∀ m ∈ ms, x ∈ Serve.walkMembers ik P m ↔ x ∈ Serve.walkMembers ik Q m) →
    (∀ m ∈ ms, ∀ st ∈ m.steps, x ∈ Serve.walkPlayers P st ↔ x ∈ Serve.walkPlayers Q st) →
    ∀ f : Fact, f.2.head? = some x →
      (f ∈ Serve.walk ik cur ms P passed ↔ f ∈ Serve.walk ik cur ms Q passed)
  players : ∀ s ns C P L o, o ∈ requests s ns C P L ↔
    ∃ r ∈ s.bound, ns.contains r.1 = true ∧
      ∃ x, (x ∈ Serve.CellRead.players s.endpoints C ∨ x ∈ Serve.CellRead.players s.supports P ∨
        x ∈ Serve.CellRead.players s.bound L) ∧
        Obj.q [roleObj r, x] = o
  dispatch : DispatchBounds reg

theorem writeBounds (reg : Reg) : WriteBounds reg where
  histories := Serve.historyMatch_correct
  isolated := isolated_input
  participant := participationConflict
  guards := Serve.Guard.agreement
  support := repairSupport
  loader := emitted
  packedRead := Serve.CellRead.packed
  filing := filing_checked
  retained := retained_memberships
  restored := restored_memberships
  surviving := surviving_filings
  residual := residual_filings
  noLookup := no_filing_lookup
  reverse := fixedProbes_correct
  owners := mem_needed
  conflict := event_conflict
  endpoints := endpoint_reads
  roles := readRoles_emitted
  reclose := fun _ _ h => ⟨repairRuns reg (readC?_sound h).2.2, loadRepairBound reg (readC?_sound h).2.2⟩
  stratum := repairStratum_same
  rounds := fun _ _ _ _ _ => repairRounds_le _ _ _
  subject := fun _ _ _ _ _ _ _ => Serve.walk_subject
  players := mem_requests
  dispatch := dispatchBounds reg

end Core
