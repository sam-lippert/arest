import LambdaHost.Core.Csdp
import LambdaHost.UefiDeadline

/- A workload is an explicit finite set of transition scenarios on decoded
requests and cell snapshots. It must cover the machine's named transitions.
The caller is responsible for establishing that it covers the reachable
requests, states, and registration environments of the deployment. -/
namespace Deadline.Uefi
open Mu Algebra Core

structure Scenario where
  transition : String
  request : Request

abbrev Edge := Forecast.Trans String

/-- Every named edge has a case and every case names an edge. This also
rejects an empty workload and a declared transition missing an endpoint. -/
def covered (m : Core.Machine) (P : List Fact) (cases : List Scenario) : Bool :=
  let routes := namedTransitions m P
  !cases.isEmpty && binOnB [m.defined, m.from, m.to, m.event] P &&
  (ofType P m.defined).all (fun row => row[1]? != some m.smd ||
    routes.any fun r => some r.1 == row.head?) &&
  routes.all (fun e => cases.any fun c => c.transition == e.1) &&
  cases.all (fun c => routes.any fun e => c.transition == e.1)

/-- No missing timing or failed call can become a zero weight. -/
def admitted (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) : Bool :=
  covered m P cases && cases.all fun c => (check defs reg p l c.request).isSome

/-- Weight every structural edge by the maximum over its named alternatives
and their checked requests. Used only with the coverage and admission checks. -/
def weight (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) (edge : Edge) : Nat :=
  Forecast.maxBy id (cases.filterMap fun c =>
    if (c.transition, edge) ∈ namedTransitions m P then check defs reg p l c.request else none)

/-- A bound on all dispatches from a status in one run. A cycle
requires an explicit bound on the number of dispatched commands. -/
def processNs (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) (start : String)
    (horizon : Option Nat) : Option Nat :=
  let graph := processOf m P
  let w := weight defs reg p l m P cases
  if admitted defs reg p l m P cases && graph.statuses.contains start then
    match horizon with
    | some n => some (Forecast.rounds graph w n start)
    | none => if Forecast.acyclicB graph then some (Forecast.forecast graph w start) else none
  else none

variable {defs : Defs} {reg : Reg} {p : Board} {l : Limit} {m : Core.Machine}
  {P : List Fact} {cases : List Scenario}

/-- Each cost in the run comes from an actual timed evaluation of a
covered workload case. A different dominated rate is allowed on each step. -/
def Realized (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) (r : Forecast.Run String) : Prop :=
  ∀ z ∈ r, ∃ c ∈ cases, (c.transition,z.1) ∈ namedTransitions m P ∧
    ∃ q v w a b, Covers p q ∧ Dispatch defs reg q l c.request v w a b ∧ z.2 = elapsed q a b

theorem checked_case (ok : admitted defs reg p l m P cases = true) {c : Scenario} (hc : c ∈ cases) :
    ∃ t, check defs reg p l c.request = some t ∧ Completes defs reg p l c.request t := by
  simp only [admitted, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 c hc
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  exact ⟨t, ht, check_sound ht⟩

/-- An offered control selects an event at the entity's current status.
The same transition identifier, source and target have a checked case
in the forecast. The case is an offline witness. Coverage of a particular
deployed caller's payload still requires a match to the workload. -/
def LinksChecked (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) : Prop :=
  ∀ du caller entity label,
    label ∈ Admissibility.links (admSchema m du P) (admPop m P) caller entity →
    ∃ c ∈ cases, ∃ edge : Edge, (c.transition, edge) ∈ namedTransitions m P ∧
      [c.transition, label] ∈ ofType P m.event ∧ (admPop m P).status entity = some edge.src ∧
      ∃ v w a b, Dispatch defs reg p l c.request v w a b ∧ asText w = some c.request.expected ∧
        elapsed p a b ≤ weight defs reg p l m P cases edge

theorem links_checked (ok : admitted defs reg p l m P cases = true) :
    LinksChecked defs reg p l m P cases := by
  intro du caller entity label link
  obtain ⟨_, tr, ht, rfl, hs, _⟩ := (Admissibility.links_iff_adm _ _ _ _ _).mp link
  have h := ok
  simp only [admitted, covered, Bool.and_eq_true] at h
  have hb := (binOnB_iff _ _).mp h.1.1.1.1.2
  obtain ⟨x, hd, he, hf, ht'⟩ := transition_facts m du P (binOn_binary hb (by simp)) tr ht
  have dest := mem_of_second (binOn_binary hb (by simp)) ht'
  let edge : Edge := ⟨tr.source, tr.target, 0, 0⟩
  have route : (x,edge) ∈ namedTransitions m P := by
    refine List.mem_flatMap.mpr ⟨x, List.mem_filterMap.mpr ⟨[x,m.smd],hd,?_⟩,
      List.mem_flatMap.mpr ⟨[x,tr.source], List.mem_filter.mpr ⟨hf,?_⟩,
        List.mem_map.mpr ⟨[x,tr.target], List.mem_filter.mpr ⟨dest,?_⟩, rfl⟩⟩⟩ <;> simp
  obtain ⟨c, hc, name⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.1.2 _ route)
  have eq : c.transition = x := beq_iff_eq.mp name
  subst x
  obtain ⟨t,checked,complete⟩ := checked_case ok hc
  obtain ⟨v,w,a,b,run,reply,_,cost,_⟩ := complete.2 p (Covers.refl p)
  refine ⟨c,hc,edge,route,he,hs,v,w,a,b,run,reply,Nat.le_trans cost ?_⟩
  exact Forecast.le_maxBy (g := id) (b := t)
    (List.mem_filterMap.mpr ⟨c,hc,by simp [route,checked]⟩)

theorem within_weight {r : Forecast.Run String} (ok : admitted defs reg p l m P cases = true)
    (hr : Realized defs reg p l m P cases r) :
    Forecast.Within (weight defs reg p l m P cases) r := by
  intro z hz
  obtain ⟨c,hc,he,q,v,w,a,b,hq,hd,ht⟩ := hr z hz
  obtain ⟨t, hc', _⟩ := checked_case ok hc
  rw [ht]
  refine Nat.le_trans (dispatch_bound hc' hq hd) ?_
  unfold weight
  exact Forecast.le_maxBy (g := id) (b := t)
    (List.mem_filterMap.mpr ⟨c,hc,by simp [he, hc']⟩)

/-- A bounded prefix works on a graph with loops as well. -/
theorem prefix_bound {g : Forecast.Machine String} {w : Edge → Nat}
    {start : String} {path : List Edge} {n : Nat} (hp : Forecast.IsPath g start path)
    (len : path.length ≤ n) : Forecast.total w path ≤ Forecast.rounds g w n start := by
  induction path generalizing start n with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      obtain ⟨he, hs, hp⟩ := hp
      have tail := ih hp (Nat.le_of_succ_le_succ len)
      refine Nat.le_trans (Nat.add_le_add_left tail (w t)) ?_
      exact Forecast.le_maxBy (g := fun a => w a + Forecast.rounds g w n a.dst)
        (Forecast.mem_outs.mpr ⟨he, hs⟩)

def WithinHorizon (n : Option Nat) (r : Forecast.Run String) : Prop :=
  match n with
  | none => True
  | some k => r.length ≤ k

def ProcessBound (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) (start : String)
    (n : Option Nat) (t : Nat) : Prop :=
  LinksChecked defs reg p l m P cases ∧
  (∀ c ∈ cases, ∃ k, Completes defs reg p l c.request k) ∧
  ∀ r, Forecast.IsPath (processOf m P) start (r.map Prod.fst) → WithinHorizon n r →
    Realized defs reg p l m P cases r → Forecast.spent r ≤ t

/-- Execution witnesses supply the transition costs used by Forecast.run_sound. -/
theorem process_sound {start : String} {n : Option Nat} {t : Nat}
    (ok : processNs defs reg p l m P cases start n = some t) :
    ProcessBound defs reg p l m P cases start n t := by
  unfold processNs at ok
  simp only at ok
  split at ok
  case isFalse => contradiction
  next h =>
    simp only [Bool.and_eq_true] at h
    have ha := h.1
    refine ⟨links_checked ha, ?_, ?_⟩
    · intro c hc
      obtain ⟨k,_,h⟩ := checked_case ha hc
      exact ⟨k,h⟩
    · intro r path len e
      have hw := within_weight ha e
      cases n with
      | some k =>
        cases ok
        exact Nat.le_trans (Forecast.spent_le_total hw) (prefix_bound path (by simpa [WithinHorizon] using len))
      | none =>
        simp only at ok
        split at ok
        · next ac =>
          cases ok
          exact Forecast.run_sound (processOf_closed _ _) ((process_acyclic _ _).mp ac) path hw
        · contradiction

/-- The deadline for a whole sequence of dispatches may differ from
the per-command deadline in l. Waiting between commands is excluded. -/
def meetsDeadline (defs : Defs) (reg : Reg) (p : Board) (l : Limit)
    (m : Core.Machine) (P : List Fact) (cases : List Scenario) (start : String)
    (n : Option Nat) (deadlineNs : Nat) : Bool :=
  match processNs defs reg p l m P cases start n with
  | none => false
  | some t => decide (t ≤ deadlineNs)

theorem meetsDeadline_sound {start : String} {n : Option Nat} {deadlineNs : Nat}
    (ok : meetsDeadline defs reg p l m P cases start n deadlineNs = true) :
    ProcessBound defs reg p l m P cases start n deadlineNs := by
  unfold meetsDeadline at ok
  cases h : processNs defs reg p l m P cases start n with
  | none => simp [h] at ok
  | some t =>
    simp [h] at ok
    obtain ⟨links,cs,bound⟩ := process_sound h
    exact ⟨links,cs,fun r path len seen => Nat.le_trans (bound r path len seen) ok⟩

end Deadline.Uefi
