import LambdaHost.Deadline
import LambdaHost.UefiWire

/- The dispatch contract in tools/rust-host/src/lib.rs, api. The cell
population, request, expected answer and registration environment are
inputs to offline verification. The model covers a single dispatch from
decoded fields through formatting. Firmware startup, waiting for data
or socket progress and delivery are outside that interval. -/
namespace Deadline.Uefi
open Mu Algebra

structure Request where
  cells : Array V
  method : String
  resource : String
  caller : String
  fillers : List String
  expected : String

def Request.input (r : Request) : V :=
  .q #[.q r.cells, .s r.method, .s r.resource, .s r.caller, .q (r.fillers.map V.s).toArray]

def asText : V → Option String
  | .s s => some s
  | .n n => some (toString n)
  | .q _ => none

/-- All costs are inclusive upper bounds in nanoseconds. The caller
supplies a bound for constructing arguments and extracting the result,
and a separate bound for blocking and preemption during one dispatch. -/
structure Board where
  rates : Rates
  framingNs : Nat
  interferenceNs : Nat

structure Covers (p q : Board) : Prop where
  rates : Dominates p.rates q.rates
  framing : q.framingNs ≤ p.framingNs
  interference : q.interferenceNs ≤ p.interferenceNs

theorem Covers.refl (p : Board) : Covers p p :=
  ⟨Dominates.refl _, Nat.le_refl _, Nat.le_refl _⟩

def elapsed (p : Board) (a b : Meter) :=
  p.framingNs + a.ns + b.ns + p.interferenceNs

/-- One step budget is shared by the two applications. Failure to
produce the expected text, a cost gap or an exhausted budget rejects
the case. A deadline is checked even when the command itself succeeds. -/
def check (defs : Defs) (reg : Reg) (p : Board) (l : Limit) (r : Request) : Option Nat := do
  let (v,a) ← (run defs reg p.rates l (.s "main:api") r.input).toOption
  let (w,b) ← (run defs reg p.rates l (.s "system:show") v).toOption
  let t := elapsed p a b
  if p.rates.stepNs > 0 ∧ a.steps + b.steps ≤ l.steps ∧ asText w = some r.expected ∧ t ≤ l.deadlineNs
    then some t else none

/-- A run in the timed model. The time is derived from the two
applications. There is no assumption on the result or total latency. -/
def Dispatch (defs : Defs) (reg : Reg) (q : Board) (l : Limit) (r : Request)
    (v w : V) (a b : Meter) : Prop :=
  run defs reg q.rates l (.s "main:api") r.input = .ok (v,a) ∧
  run defs reg q.rates l (.s "system:show") v = .ok (w,b)

/-- Actual evaluator results, with a combined budget and the advertised
reply. The second call can run on the remaining budget alone. -/
def Completes (defs : Defs) (reg : Reg) (p : Board) (l : Limit) (r : Request) (t : Nat) : Prop :=
  t ≤ l.deadlineNs ∧ ∀ q, Covers p q →
  ∃ v w a b, Dispatch defs reg q l r v w a b ∧ asText w = some r.expected ∧
    a.steps + b.steps ≤ l.steps ∧ elapsed q a b ≤ t ∧
    ∀ n ≥ l.depth,
      Steps.evB defs reg l.steps n (.s "main:api") r.input 0 = .ok (v,a.steps) ∧
      Steps.evB defs reg (l.steps-a.steps) n (.s "system:show") v 0 = .ok (w,b.steps)

private theorem replay {defs : Defs} {reg : Reg} {p : Rates} {l : Limit} {f x v : V} {a : Meter}
    (h : run defs reg p l f x = .ok (v,a)) {n cap : Nat} (hn : l.depth ≤ n) (hc : a.steps ≤ cap) :
    Steps.evB defs reg cap n f x 0 = .ok (v,a.steps) := by
  have counted := (Steps.budget_sound _ _ _ _ _ _ _ _ (run_budget h)).2.1
  exact Steps.budget_complete _ _ _ _ _ _ _ _ (Steps.run_mono _ _ hn counted) hc

theorem check_sound {defs : Defs} {reg : Reg} {p : Board} {l : Limit} {r : Request} {t : Nat}
    (h : check defs reg p l r = some t) : Completes defs reg p l r t := by
  unfold check at h
  cases ha : run defs reg p.rates l (.s "main:api") r.input with
  | error e => simp [ha, Except.toOption] at h
  | ok z =>
    obtain ⟨v,a⟩ := z
    cases hb : run defs reg p.rates l (.s "system:show") v with
    | error e => simp [ha, hb, Except.toOption] at h
    | ok z =>
      obtain ⟨w,b⟩ := z
      simp [ha, hb, Except.toOption] at h
      obtain ⟨⟨_,hs,hw,hl⟩,rfl⟩ := h
      refine ⟨hl, fun q hq => ?_⟩
      obtain ⟨a',ea,sa,ta⟩ := run_le hq.rates ha
      obtain ⟨b',eb,sb,tb⟩ := run_le hq.rates hb
      have steps : a'.steps + b'.steps ≤ l.steps := by omega
      exact ⟨v,w,a',b',⟨ea,eb⟩,hw,steps,
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq.framing ta) tb) hq.interference,
        fun _ hn => ⟨replay ea hn (by omega), replay eb hn (by omega)⟩⟩

/-- Any execution of the timed model is the one certified by check. -/
theorem dispatch_bound {defs : Defs} {reg : Reg} {p q : Board} {l : Limit} {r : Request} {t : Nat}
    {v w : V} {a b : Meter} (h : check defs reg p l r = some t) (hq : Covers p q)
    (e : Dispatch defs reg q l r v w a b) : elapsed q a b ≤ t := by
  obtain ⟨_,_,_,_,⟨h₁,h₂⟩,_,_,bound,_⟩ := (check_sound h).2 q hq
  rw [e.1] at h₁
  cases h₁
  rw [e.2] at h₂
  cases h₂
  exact bound

/-- Work for one connection's header and body bytes, complete four-byte comparisons
and checked dispatch. Per-byte pricing covers appending and the length
test. Socket polls, idle waits and transmitting the response are separate. -/
def headerNs (s : UefiWire.State) (byteNs windowNs dispatchNs : Nat) :=
  (s.bytes.length + s.body) * byteNs + s.windows * windowNs + s.dispatches * dispatchNs

/-- Budget a connection whose sole dispatched request, if any, is the
checked case. Fragmentation and stalled output cannot multiply the charge
for that command. Relating the decoded fields to this request remains a
caller obligation, as does bounding transport and the outer polling loop. -/
theorem header_bound {defs : Defs} {reg : Reg} {p q : Board} {l : Limit} {r : Request} {t : Nat}
    {v w : V} {a b : Meter} (h : check defs reg p l r = some t) (hq : Covers p q)
    (e : Dispatch defs reg q l r v w a b) (length : List UInt8 → Option Nat) (events : List UefiWire.Event)
    (byteNs windowNs : Nat) :
    headerNs (UefiWire.run length events) byteNs windowNs (elapsed q a b) ≤
      (UefiWire.headerCap + UefiWire.bodyCap) * byteNs + (UefiWire.headerCap - 3) * windowNs + t := by
  obtain ⟨hb,hw,hbody,_,_,hd,_⟩ := UefiWire.connection_bound length events
  unfold headerNs
  rw [hw]
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hb hbody))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hb _))
  · simpa only [Nat.one_mul] using Nat.mul_le_mul hd (dispatch_bound h hq e)

/-- Optional extension through a bounded number of returning transmit
attempts. The per-poll cost includes control overhead. There is no
assumption here that an arbitrary HTTP request has a bounded retry count. -/
def recycleNs (perPoll : Nat) (attempts : List (Bool × (Nat → UefiWire.Poll))) :=
  (attempts.map fun a => UefiWire.recycleCalls a.1 a.2 * perPoll).sum

theorem recycle_bound (perPoll : Nat) (attempts : List (Bool × (Nat → UefiWire.Poll))) :
    recycleNs perPoll attempts ≤ attempts.length * (UefiWire.recycleCap * perPoll) := by
  induction attempts with
  | nil => simp [recycleNs]
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (UefiWire.recycle_time_le _ _ _) ih

end Deadline.Uefi
