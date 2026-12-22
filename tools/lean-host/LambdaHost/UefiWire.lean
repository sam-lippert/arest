import Std

/-! Bounds for the wire loops in engine/os/src/wire.rs.

The model takes the results of firmware and socket calls as inputs. A call
count presumes each call returns. Times per call, socket progress, available
memory and the connection between this model and the Rust binary are separate
obligations.
-/

namespace UefiWire

/-! SnpTx::consume. Each successful transmission starts at zero spins.
Only Ok(None) with spins below the limit continues the loop. -/

inductive Poll where
  | ready
  | busy
  | failed

def spinLimit : Nat := 100000
def recycleCap : Nat := spinLimit + 1

/-- The current poll counts even at the limit, where all three results exit. -/
def polls (status : Nat → Poll) (spins : Nat) : Nat → Nat
  | 0 => 1
  | remaining + 1 =>
    match status spins with
    | .busy => polls status (spins + 1) remaining + 1
    | .ready | .failed => 1

def recycleCalls (sent : Bool) (status : Nat → Poll) : Nat :=
  if sent then polls status 0 spinLimit else 0

theorem polls_bound (status : Nat → Poll) (spins remaining : Nat) :
    polls status spins remaining ≤ remaining + 1 := by
  induction remaining generalizing spins with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [polls]
    cases status spins with
    | busy => exact Nat.succ_le_succ (ih _)
    | ready | failed => exact Nat.succ_le_succ (Nat.zero_le _)

theorem recycle_bound (sent : Bool) (status : Nat → Poll) :
    recycleCalls sent status ≤ recycleCap := by
  cases sent with
  | false => exact Nat.zero_le _
  | true => exact polls_bound status 0 spinLimit

/-- The final call can return a buffer, an error, or still be busy.
The same bound is attained in all three cases. -/
theorem polls_full (status : Nat → Poll) (spins remaining : Nat)
    (busy : ∀ i, spins ≤ i → i < spins + remaining → status i = .busy) :
    polls status spins remaining = remaining + 1 := by
  induction remaining generalizing spins with
  | zero => rfl
  | succ n ih =>
    rw [polls, busy spins (Nat.le_refl _) (by omega)]
    exact congrArg Nat.succ (ih (spins + 1) fun i lo hi => busy i (by omega) (by omega))

theorem recycle_tight : recycleCalls true (fun _ => .busy) = recycleCap :=
  polls_full (fun _ => .busy) 0 spinLimit (by intros; rfl)

theorem recycle_time_le (sent : Bool) (status : Nat → Poll) (perCall : Nat) :
    recycleCalls sent status * perCall ≤ recycleCap * perCall :=
  Nat.mul_le_mul_right perCall (recycle_bound sent status)

/-! One connection in tools/rust-host/src/request.rs. Each event supplies the
bytes drained by recv (possibly none) and the socket's writability. A new
listener starts a fresh trace. Bytes are stored newest first here so that
the current four-byte suffix is a prefix. The completed or oversized
header is frozen even if the socket cannot accept a response. What a header
says of its body's length is read by length, once, when it is complete:
none refuses the request, and so does a body longer than bodyCap. -/

def headerCap : Nat := 16384
def bodyCap : Nat := 1048576

structure Event where
  received : List UInt8
  canSend : Bool

structure State where
  bytes : List UInt8 := []
  windows : Nat := 0
  complete : Bool := false
  want : Option Nat := none
  body : Nat := 0
  claimed : Bool := false
  dispatches : Nat := 0

section
variable (length : List UInt8 → Option Nat)

def receiveByte (s : State) (b : UInt8) : State :=
  if s.complete then
    if s.want.any (s.body < ·) then {s with body := s.body + 1} else s
  else if s.bytes.length ≥ headerCap then s else
    let bytes := b :: s.bytes
    let complete := bytes.take 4 == [10, 13, 10, 13]
    {s with
      bytes := bytes
      windows := s.windows + (if bytes.length ≥ 4 then 1 else 0)
      complete := complete
      want := if complete then (length bytes).filter (· ≤ bodyCap) else none}

/-- Whether there is something to answer: the whole request, or a refusal. -/
def State.ready (s : State) : Bool :=
  if s.complete then s.want.all (s.body == ·) else s.bytes.length ≥ headerCap

def claim (s : State) (writable : Bool) : State :=
  if !writable || s.claimed || !s.ready then s
  else {s with claimed := true, dispatches := s.dispatches + (if s.complete && s.want.isSome then 1 else 0)}

def tick (s : State) (e : Event) : State := claim (e.received.foldl (receiveByte length) s) e.canSend
def run (events : List Event) : State := events.foldl (tick length) {}

/-- The number of full suffix comparisons is independent of fragmentation.
An oversized header can claim a 431 response without entering dispatch. -/
def Bounded (s : State) : Prop :=
  s.bytes.length ≤ headerCap ∧ s.windows = s.bytes.length - 3 ∧ s.body ≤ bodyCap ∧
  (∀ n ∈ s.want, n ≤ bodyCap) ∧ (s.complete = false → s.body = 0) ∧
  s.dispatches ≤ 1 ∧ (s.dispatches ≠ 0 → s.claimed = true ∧ s.complete = true)

private theorem receive_bound {s : State} (h : Bounded s) (b : UInt8) :
    Bounded (receiveByte length s b) := by
  obtain ⟨hl, hw, hb, hn, h0, hd, hc⟩ := h
  unfold receiveByte
  split
  · rename_i done
    split
    · rename_i more
      obtain ⟨n, mem, lt⟩ : ∃ n, s.want = some n ∧ s.body < n := by simpa [Option.any_eq_true] using more
      exact ⟨hl, hw, Nat.le_trans lt (hn n mem), hn, fun f => absurd (done.symm.trans f) (by simp), hd, hc⟩
    · exact ⟨hl, hw, hb, hn, h0, hd, hc⟩
  · rename_i open_
    split
    · exact ⟨hl, hw, hb, hn, h0, hd, hc⟩
    · have hz : s.dispatches = 0 := Classical.byContradiction fun hn => open_ (hc hn).2
      have hb0 := h0 (by simpa using open_)
      refine ⟨by simp only [List.length_cons]; omega, ?_, hb, ?_, fun _ => hb0, hd, fun hn => absurd hz hn⟩
      · simp only [List.length_cons]; split <;> omega
      · intro n mem
        simp only at mem
        split at mem
        · simpa using (Option.mem_filter_iff.mp mem).2
        · simp at mem

private theorem claim_bound {s : State} (h : Bounded s) (writable : Bool) :
    Bounded (claim s writable) := by
  unfold claim
  split
  · exact h
  · rename_i hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hb
    obtain ⟨hl, hw, hbody, hn, h0, _, hc⟩ := h
    have hz : s.dispatches = 0 := Classical.byContradiction fun hn => hb.1.2 (hc hn).1
    refine ⟨hl, hw, hbody, hn, h0, ?_, fun hd => ⟨rfl, ?_⟩⟩
    · simp only [hz]; split <;> omega
    · cases done : s.complete
      · simp [hz, done] at hd
      · rfl

/-- Per connection, over any finite prefix of polls, including stalls,
fragmented requests and trailing bytes after the first request. -/
theorem connection_bound (events : List Event) : Bounded (run length events) := by
  have bytes : ∀ (bs : List UInt8) s, Bounded s → Bounded (bs.foldl (receiveByte length) s) := by
    intro bs
    induction bs with
    | nil => exact fun _ h => h
    | cons b bs ih => exact fun _ h => ih _ (receive_bound length h b)
  suffices ∀ s, Bounded s → Bounded (events.foldl (tick length) s) from
    this {} (by simp [Bounded])
  induction events with
  | nil => exact fun _ h => h
  | cons e events ih => exact fun _ h => ih _ (claim_bound (bytes _ _ h) _)

end

#guard (run (fun _ => some 0) [⟨[13, 10], true⟩, ⟨[13, 10], false⟩, ⟨[], false⟩]).dispatches == 0
#guard (run (fun _ => some 0) [⟨[13, 10, 13], false⟩, ⟨[10, 65], false⟩, ⟨[], true⟩, ⟨[], true⟩]).dispatches == 1
#guard (run (fun _ => some 0) [⟨[13, 10, 13], false⟩, ⟨[10, 65], false⟩, ⟨[], true⟩, ⟨[], true⟩]).windows == 1
#guard (run (fun _ => some 2) [⟨[13, 10, 13, 10, 65], true⟩, ⟨[], true⟩]).dispatches == 0
#guard (run (fun _ => some 2) [⟨[13, 10, 13, 10, 65], true⟩, ⟨[66, 67], true⟩, ⟨[68], true⟩]).dispatches == 1
#guard (run (fun _ => none) [⟨[13, 10, 13, 10], true⟩]).claimed
#guard (run (fun _ => some (bodyCap + 1)) [⟨[13, 10, 13, 10], true⟩]).dispatches == 0

end UefiWire
