import Std

/-! Bounds for the wire loops in engine/os/src/main.rs.

The model takes the results of firmware and socket calls as inputs. A call
count presumes each call returns. Times per call, socket progress, available
memory and the connection between this model and the Rust binary are separate
obligations. The poll counter named fake_ms in the driver is not a clock.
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

/-! One connection in engine/os/src/headers.rs. Each event supplies the
bytes drained by recv (possibly none) and the socket's writability. A new
listener starts a fresh trace. Bytes are stored newest first here so that
the current four-byte suffix is a prefix. The completed or oversized
header is frozen even if the socket cannot accept a response. -/

def headerCap : Nat := 16384

structure Event where
  received : List UInt8
  canSend : Bool

structure State where
  bytes : List UInt8 := []
  windows : Nat := 0
  complete : Bool := false
  claimed : Bool := false
  dispatches : Nat := 0

def receive (s : State) : List UInt8 → State
  | [] => s
  | b :: rest =>
    if s.complete || s.bytes.length ≥ headerCap then s else
    let bytes := b :: s.bytes
    receive {s with
      bytes := bytes
      windows := s.windows + (if bytes.length ≥ 4 then 1 else 0)
      complete := bytes.take 4 == [10, 13, 10, 13]} rest

def claim (s : State) (writable : Bool) : State :=
  if !writable || s.claimed || (!s.complete && s.bytes.length < headerCap) then s
  else {s with claimed := true, dispatches := s.dispatches + (if s.complete then 1 else 0)}

def tick (s : State) (e : Event) : State := claim (receive s e.received) e.canSend
def run (events : List Event) : State := events.foldl tick {}

/-- The number of full suffix comparisons is independent of fragmentation.
An oversized header can claim a 431 response without entering dispatch. -/
def Bounded (s : State) : Prop :=
  s.bytes.length ≤ headerCap ∧ s.windows = s.bytes.length - 3 ∧
  s.dispatches ≤ 1 ∧ (s.dispatches ≠ 0 → s.claimed = true ∧ s.complete = true)

private theorem receive_bound {s : State} (h : Bounded s) (bs : List UInt8) :
    Bounded (receive s bs) := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih =>
    rw [receive]
    split
    · exact h
    · apply ih
      rename_i hb
      simp at hb
      obtain ⟨_, hw, hd, hc⟩ := h
      have hz : s.dispatches = 0 := Classical.byContradiction fun hn =>
        Bool.noConfusion (hb.1.symm.trans (hc hn).2)
      simp only [Bounded, List.length_cons, hz]
      split <;> omega

private theorem claim_bound {s : State} (h : Bounded s) (writable : Bool) :
    Bounded (claim s writable) := by
  unfold claim
  split
  · exact h
  · rename_i hb
    simp at hb
    obtain ⟨hl, hw, _, hc⟩ := h
    have hz : s.dispatches = 0 := Classical.byContradiction fun hn =>
      Bool.noConfusion (hb.1.2.symm.trans (hc hn).1)
    cases s.complete <;> simp [Bounded, hl, hw, hz]

/-- Per connection, over any finite prefix of polls, including stalls,
fragmented requests and trailing bytes after the first request. -/
theorem connection_bound (events : List Event) : Bounded (run events) := by
  suffices ∀ s, Bounded s → Bounded (events.foldl tick s) from
    this {} (by simp [Bounded])
  induction events with
  | nil => exact fun _ h => h
  | cons e events ih => exact fun _ h => ih _ (claim_bound (receive_bound h _) _)

#guard (run [⟨[13, 10], true⟩, ⟨[13, 10], false⟩, ⟨[], false⟩]).dispatches == 0
#guard (run [⟨[13, 10, 13], false⟩, ⟨[10, 65], false⟩, ⟨[], true⟩, ⟨[], true⟩]).dispatches == 1
#guard (run [⟨[13, 10, 13], false⟩, ⟨[10, 65], false⟩, ⟨[], true⟩, ⟨[], true⟩]).windows == 1

end UefiWire
