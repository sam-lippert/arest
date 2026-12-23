import LambdaHost.Core.Filing
import LambdaHost.Core.HistoryBounds
import LambdaHost.Core.ReachReads
import LambdaHost.Core.GuardAgreement
import LambdaHost.Core.ProcessDeadline

namespace Core
open Mu Algebra
open Serve.RoleRead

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

/-- The signed repair program closes the conclusions a change asks for,
where nothing else can follow from what it loads. With an adequate stack
it completes under its calculated step budget. -/
def RepairRuns (reg : Reg) (S : CSchema) : Prop :=
  ∀ (defs : Defs) (pk : String → Obj → Nat), BaseDefs defs → KeyedSteps defs reg pk →
  ∀ (H : List String) (s : List Fact), Signed.Idle S.rules H s →
    answersA (repairStrata H (strataA S)) s = true →
    ∃ k depth, k ≤ repairCost (psCore pk) S H s ∧
      ∀ budget ≥ repairCost (psCore pk) S H s, ∀ d ≥ depth,
        Steps.evB defs reg budget d (repairModelV S) (Obj.q [popObj s, atoms H]).toV 0 =
          .ok ((popObj (closeStrataA (repairStrata H (strataA S)) s)).toV, k)

theorem repairRuns (reg : Reg) {S : CSchema} (wf : WF S) : RepairRuns reg S := by
  intro defs pk hd hk H s idle answers
  obtain ⟨k,run,le⟩ := repairModelV_steps hd (primSteps_core hd hk) (dedupSteps_core hk) S H s idle
    (fun a ha => (wf.2 a ha).1) answers
  obtain ⟨depth,enough⟩ := run.mono
  refine ⟨k,depth,le,fun B hB d hd' => Steps.budget_complete _ _ _ _ _ _ _ _ ?_ (Nat.le_trans le hB)⟩
  have h := enough d hd'
  simp only [Steps.runO, Steps.run] at h
  exact toOption_eq_some.mp h

/-- A signed edit that restores every membership it can remove, and
introduces none that were absent, preserves all that follow from them.
Lost support may include any subset of the old rows filed by the drops. -/
theorem restored_memberships (ik own : String) (up : Membership.Links) (old lost added : List Fact)
    (known : ∀ f ∈ sliceOf added own, f ∈ old)
    (restored : ∀ f ∈ sliceOf lost own, f ∈ added) :
    Same (Membership.follow ik own up ((old.filter fun f => !lost.contains f) ++ added))
      (Membership.follow ik own up old) := by
  refine Membership.follow_same fun f => ?_
  simp [sliceOf] at *
  grind

/-- A withdrawal can remove a reference directly or by loss of its
last dependent witness. The test is conservative over all requested
withdrawals. An explicitly withdrawn independent reference still counts. -/
theorem surviving_filings (ik own : String) (up : Membership.Links) (independent : List String)
    (old drops filings unsupported added : List Fact)
    (known : ∀ f ∈ sliceOf added own, f ∈ old)
    (actual : ∀ f ∈ unsupported, f ∈ filings ∧ f.2[1]? ∉ independent.map some)
    (restored : ∀ f ∈ sliceOf drops own ++ filings.filter
      (fun f => !((independent.map some).contains f.2[1]?)), f ∈ added) :
    Same (Membership.follow ik own up ((old.filter fun f => !(drops ++ unsupported).contains f) ++ added))
      (Membership.follow ik own up old) := by
  apply restored_memberships _ _ _ _ _ _ known
  intro f hf
  obtain ⟨mem, key⟩ := List.mem_filter.mp hf
  apply restored f
  rcases List.mem_append.mp mem with direct | inferred
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨direct, key⟩)
  · have h := actual f inferred
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨h.1, by simp [h.2]⟩)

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
theorem no_filing_lookup (A : Serve.App) (db removed old : Obj) (dropped added : List Obj)
    (inferred : evF (Serve.inferredF A) removed = some (.q dropped))
    (restored : ∀ f ∈ dropped, f ∈ added) (size : added.length < 2^62) :
    evF (Serve.lostFilingsF A) (.q [db, removed, .q added, old]) = some (.q []) := by
  let x := Obj.q [db, removed, .q added, old]
  let pending := Form.comp diffF (.pair (.comp (Serve.inferredF A) (.sel 2)) (.sel 3))
  have diff : except dropped added = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨lost, absent⟩ := mem_except.mp hy
    exact absent (restored y lost)
  have one : evF (.sel 1) x = some db := rfl
  have two : evF (.sel 2) x = some removed := rfl
  have three : evF (.sel 3) x = some (.q added) := rfl
  have four : evF (.sel 4) x = some old := rfl
  have empty : evF pending x = some (.q []) := by
    unfold pending
    rw [evF_comp, evF_pair, evF_comp, two, Option.bind_some, inferred, Option.bind_some, three,
        Option.bind_some, Option.bind_some, diffF_correct _ _ size, diff]
  rw [Serve.lostFilingsF, evF_comp]
  change (evF (listF [.sel 1, .sel 2, pending, .sel 4]) x).bind _ = _
  rw [evF_listF, List.mapM_cons, one, List.mapM_cons, two, List.mapM_cons, empty, List.mapM_cons, four]
  rfl

/-- The reads of a change: the filings held of what it files, each read of
the plan for each value of a tag it reaches, and the history of each of its
subjects. None depends on how much else the store holds. -/
def changeQueryBound (A : Serve.App) (changes values : Nat) :=
  let n := (Serve.triggers A).length
  1 + values * A.reach.reads.length + n * ((1 + n) * changes)

/-- Lookup and signed closure costs. The first factor depends only on
the change and the values it reaches. The second is calculated on the
repair input. Use a maximum over admitted inputs for a static budget.
Other work (including preparation, validation, SQL commit and effects)
must be charged separately. -/
def loadRepairNs (A : Serve.App) (changes values readNs steps stepNs : Nat) :=
  changeQueryBound A changes values * readNs + steps * stepNs

def LoadRepairBound (reg : Reg) (S : CSchema) : Prop :=
  ∀ (defs : Defs) (pk : String → Obj → Nat), BaseDefs defs → KeyedSteps defs reg pk →
  ∀ (H : List String) (s : List Fact), Signed.Idle S.rules H s → answersA (repairStrata H (strataA S)) s = true →
  ∀ (A : Serve.App) load arity db O E vs asks, Reach.Reached defs reg A.reach load arity db O E vs asks →
  ∀ filed old x (C : List Fact) history, evF filed x = some (popObj C) →
    evF (Serve.historyProbesF A filed old) x = some (.q history) →
  ∀ (changes readNs stepNs : Nat), C.length ≤ changes →
  ∀ (lookup compute : List Nat) (v : V),
    lookup.length ≤ 1 + asks + history.length → (∀ t ∈ lookup, t ≤ readNs) → (∀ t ∈ compute, t ≤ stepNs) →
    Steps.Steps defs reg (repairModelV S) (Obj.q [popObj s, atoms H]).toV v compute.length →
    ∃ values ≤ A.reach.tags.length * vs.length,
      lookup.sum + compute.sum ≤ loadRepairNs A changes values readNs (repairCost (psCore pk) S H s) stepNs

theorem loadRepairBound (reg : Reg) {S : CSchema} (wf : WF S) : LoadRepairBound reg S := by
  intro defs pk hd hk H s idle answers A load arity db O E vs asks reached filed old x C history hf hh
    changes readNs stepNs hc lookup compute v hq ht hw exec
  obtain ⟨done, _, _, _, _, _, size, cost⟩ := reached.reached
  refine ⟨done.length, size, ?_⟩
  have probes : lookup.length ≤ changeQueryBound A changes done.length :=
    Nat.le_trans hq (Nat.add_le_add (Nat.add_le_add_left cost 1)
      (Nat.le_trans (Serve.historyProbes_bound hf hh) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))))
  obtain ⟨k,hk',le⟩ := repairModelV_steps hd (primSteps_core hd hk) (dedupSteps_core hk) S H s idle (fun a ha => (wf.2 a ha).1) answers
  have hlen := (exec.unique hk').2
  exact Nat.add_le_add (charges_le lookup probes ht)
    (charges_le compute (show compute.length ≤ _ from hlen.symm ▸ le) hw)

open Deadline.Uefi

/-- Bound dispatch, the reading of a request, and recycling for a bounded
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
  connection : ∀ length events, UefiWire.Bounded (UefiWire.run length events)
  header : ∀ defs p q l r t v w a b length events byteNs windowNs,
    check defs reg p l r = some t → Deadline.Uefi.Covers p q → Dispatch defs reg q l r v w a b →
    headerNs (UefiWire.run length events) byteNs windowNs (elapsed q a b) ≤
      (UefiWire.headerCap + UefiWire.bodyCap) * byteNs + (UefiWire.headerCap - 3) * windowNs + t

theorem dispatchBounds (reg : Reg) : DispatchBounds reg where
  one := fun _ _ _ _ _ h => check_sound h
  process := fun _ _ _ _ _ _ _ _ _ h => process_sound h
  deadline := fun _ _ _ _ _ _ _ _ _ h => meetsDeadline_sound h
  transmit := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hc exe len =>
    Nat.add_le_add (dispatch_bound h hc exe)
      (Nat.le_trans (recycle_bound _ _) (Nat.mul_le_mul_right _ len))
  tight := UefiWire.recycle_tight
  connection := UefiWire.connection_bound
  header := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hc exe => header_bound h hc exe _ _ _ _

/-- What a write loads and what it costs. The round bound uses the
population entering each stratum after its aggregate step. -/
structure WriteBounds (reg : Reg) : Prop where
  histories : ∀ ik ms r x P,
    evF (Serve.historyMatchF ik ms) (.q [.q [roleObj r, .a x], popObj P]) =
      some (tv (Serve.historyMatch ik ms r x P))
  guards : Serve.Guard.Agreement
  reach : Reach.Correct reg
  filed : ∀ ik own (fl : Serve.Filing) up, fl.follows up = true → ∀ P,
    Same (Membership.follow ik own up (Serve.filed own fl.heads P)) (Serve.filed ik fl P)
  left : ∀ ik own up (P gone : List Fact), (∀ f ∈ sliceOf P own, f.2.length = 2) → ∀ x t u, (own, [x, t]) ∈ P →
    (own, [x, t]) ∉ gone → (u = t ∨ u ∈ Membership.above up t) →
    (ik, [x, u]) ∈ Membership.follow ik own up (P.filter fun f => !gone.contains f)
  restored : ∀ ik own up old lost added, (∀ f ∈ sliceOf added own, f ∈ old) →
    (∀ f ∈ sliceOf lost own, f ∈ added) →
    Same (Membership.follow ik own up ((old.filter fun f => !lost.contains f) ++ added))
      (Membership.follow ik own up old)
  surviving : ∀ ik own up (independent : List String) (old drops filings unsupported added : List Fact),
    (∀ f ∈ sliceOf added own, f ∈ old) →
    (∀ f ∈ unsupported, f ∈ filings ∧ f.2[1]? ∉ independent.map some) →
    (∀ f ∈ sliceOf drops own ++ filings.filter
      (fun f => !((independent.map some).contains f.2[1]?)), f ∈ added) →
    Same (Membership.follow ik own up ((old.filter fun f => !(drops ++ unsupported).contains f) ++ added))
      (Membership.follow ik own up old)
  residual : ∀ prior dropped added full focused,
    (∀ f ∈ except dropped added, f ∈ full ↔ f ∈ focused) →
    dedupL (except prior (except dropped full) ++ added) =
    dedupL (except prior (except (except dropped added) focused) ++ added)
  noLookup : ∀ A db removed old dropped added,
    evF (Serve.inferredF A) removed = some (.q dropped) →
    (∀ f ∈ dropped, f ∈ added) → added.length < 2^62 →
    evF (Serve.lostFilingsF A) (.q [db, removed, .q added, old]) = some (.q [])
  reclose : ∀ Q S, readC? Q = some S → RepairRuns reg S ∧ LoadRepairBound reg S
  rounds : ∀ R H (s : List Fact) rows arity, s.length ≤ rows → (∀ f ∈ s, f.2.length ≤ arity) →
    roundsUB (repairRules H R) s ≤ repairRoundCap R H rows arity
  subject : ∀ ik cur passed x ms P Q,
    (∀ m ∈ ms, x ∈ Serve.walkMembers ik P m ↔ x ∈ Serve.walkMembers ik Q m) →
    (∀ m ∈ ms, ∀ st ∈ m.steps, x ∈ Serve.walkPlayers P st ↔ x ∈ Serve.walkPlayers Q st) →
    ∀ f : Fact, f.2.head? = some x →
      (f ∈ Serve.walk ik cur ms P passed ↔ f ∈ Serve.walk ik cur ms Q passed)
  dispatch : DispatchBounds reg

theorem writeBounds (reg : Reg) : WriteBounds reg where
  histories := Serve.historyMatch_correct
  guards := Serve.Guard.agreement
  reach := Reach.correct reg
  filed := fun _ _ _ _ h => Serve.follow_heads h
  left := fun _ _ _ _ _ pairs _ _ _ row left hu => Membership.follow_left pairs row left hu
  restored := restored_memberships
  surviving := surviving_filings
  residual := residual_filings
  noLookup := no_filing_lookup
  reclose := fun _ _ h => ⟨repairRuns reg (readC?_sound h).2.2, loadRepairBound reg (readC?_sound h).2.2⟩
  rounds := fun _ _ _ _ _ => repairRounds_le _ _ _
  subject := fun _ _ _ _ _ _ _ => Serve.walk_subject
  dispatch := dispatchBounds reg

end Core
