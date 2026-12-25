import LambdaHost.Core.Filing
import LambdaHost.Core.RoleReads
import LambdaHost.Core.Moves
import LambdaHost.Core.ReachReads
import LambdaHost.Core.Change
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

/-- What a write loads, and what follows from the change it makes. -/
structure WriteBounds (reg : Reg) : Prop where
  moves : Serve.Moves.Sound
  guards : Serve.Guard.Agreement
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
  follows : Change.Correct
  dispatch : DispatchBounds reg

theorem writeBounds (reg : Reg) : WriteBounds reg where
  moves := Serve.Moves.sound
  guards := Serve.Guard.agreement
  filed := fun _ _ _ _ h => Serve.follow_heads h
  left := fun _ _ _ _ _ pairs _ _ _ row left hu => Membership.follow_left pairs row left hu
  restored := restored_memberships
  surviving := surviving_filings
  residual := residual_filings
  follows := Change.correct
  dispatch := dispatchBounds reg

end Core
