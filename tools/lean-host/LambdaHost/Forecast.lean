import LambdaHost.Finiteness

/-
THE FORECAST: A PROCESS'S COST AND LATENCY CALCULATED FROM THE ESTIMATES ON ITS TRANSITIONS, AND BOUNDING EVERY RUN.

The metamodel (metamodel/state.md) gives a Transition an Estimated Cost and an Estimated Latency, says which Status
leads to which, and holds, alethically, that no Status is reached again in its State Machine Definition: a process
does not loop. Its comment on what may come next says that no sum is derived along leads-to, because a sum along it is
a rule that introduces a value and recurses along leads-to, and the paper's Lemma 1 (LambdaHost.Finiteness) assumes
that no value-introducing rule lies on a cycle. This module proves that the sum may be derived all the same, under the
hypothesis the metamodel already states.

What is modelled. A machine (Machine) is a finite list of statuses and a list of transitions, each from a status to a
status with a cost and a latency in Nat (the smallest currency unit, milliseconds); two statuses may be joined by
several transitions. A weight (`w : Trans σ → Nat`) is either estimate, or any other: every theorem is stated once,
over any weight. Closed: every transition joins statuses of the machine. Acyclic: no path of one or more transitions
leads from a status back to itself (state.md's 'Status is reached again'), checked by Corollary 1's query
(acyclicB, acyclicB_iff).

The rule. A status's forecast is the largest, over the transitions leaving it, of the transition's weight plus its
target's forecast; zero where none leaves (step). It introduces a value and reads itself along leads-to.

Proved. (Extended finiteness.) The operator is monotone (step_mono); iterated from all zero it rises (rounds_rise,
inflationary along the iteration), and every value it gives a status is the weight of a path from that status of at
most as many transitions as rounds (rounds_mem_paths), so it stays among finitely many candidate values fixed in
advance (rounds_mem_cands; cands, finite because the machine is acyclic). On a closed acyclic machine every path has
fewer transitions than there are statuses (path_length_lt); a status all of whose paths have at most n transitions is
settled after n rounds (rounds_settle, rounds_stable), so the iteration is a fixed point within |statuses| rounds
(forecast_fixed, rounds_eq_forecast), the only one (fixed_unique), and below every assignment the rule cannot raise
(forecast_least), so the least. On a cycle of positive weight no assignment is closed under the rule at all
(no_closed_on_cycle): the values climb without end, which is what Lemma 1's hypothesis guards against. As Lemma 1
itself: the facts 'a path from s weighs v' are the least fixed point of an Operator over the finite candidates
(weighsOp, weighs_iff), and the forecast is their largest value at s (forecast_eq_weighs).

The hypothesis that replaces 'no value-introducing rule on a cycle': the value-introducing rule reads its own head only
at the statuses the head's status leads to, and leads-to is acyclic in the population (no Status is reached again).
The rule is on a cycle of rules (it reads itself), but its recursion descends along a relation of height below
|statuses|, which bounds both its depth (the rounds) and its values (path sums over the finitely many paths).

(The heaviest path.) Paths are finitely many (paths, mem_paths) and each weighs at most the forecast
(path_le_forecast); some path to a status no transition leaves weighs exactly the forecast (forecast_attained), so the
forecast is the maximum over the paths to such statuses (forecast_eq_heaviest) and the least bound
(forecast_least_bound).

(Soundness.) A run is a path taken with an actual weight on each transition; where each actual is at most its
transition's estimate, the run's total is at most the forecast (run_sound; run_cost_sound, run_latency_sound).

(Composition.) A path so far plus the forecast where it stands is at most the forecast where it started (through), and a
run's total is at most what it has spent so far plus the forecast where it stands (run_through). A status whose stay is
a sub-machine's run contributes that sub-machine's forecast as its weight (subStay, withStay), and the nested run is
bounded by the composed forecast (nested_sound).

Executable: outs, step, rounds, forecast, pathsUpTo, paths, heaviest, cands, weighs, subStay, withStay, acyclicB,
closedB (the exhibits are checked by `decide`: a request with a branch and a join, whose forecast is its longer
branch; the same with a sub-machine in one status; a machine with a loop, which the check refuses and whose rounds
never settle).

What is not modelled. An unestimated transition: state.md leaves it unknown, not free, and here every transition
carries a figure. Guards, events, and which transition a run takes: a run is any path.
-/

namespace Forecast
open Finiteness

set_option linter.unusedSectionVars false

/-! ## Machines -/

/-- A transition: from a status to a status, with its estimated cost (smallest currency unit) and latency
(milliseconds). -/
structure Trans (σ : Type) where
  src : σ
  dst : σ
  cost : Nat
  latency : Nat
deriving DecidableEq, Repr

/-- A machine: its statuses and its transitions, several of which may join the same two statuses. -/
structure Machine (σ : Type) where
  statuses : List σ
  trans : List (Trans σ)

variable {σ : Type} [DecidableEq σ]

/-- The leads-to edges: a pair for each transition. -/
def Machine.edges (M : Machine σ) : List (σ × σ) := M.trans.map fun t => (t.src, t.dst)

/-- Every transition joins statuses of the machine. -/
def Closed (M : Machine σ) : Prop := ∀ t ∈ M.trans, t.src ∈ M.statuses ∧ t.dst ∈ M.statuses

def closedB (M : Machine σ) : Bool :=
  M.trans.all fun t => decide (t.src ∈ M.statuses) && decide (t.dst ∈ M.statuses)

theorem closedB_iff (M : Machine σ) : closedB M = true ↔ Closed M := by
  simp [closedB, Closed]

/-- No status is reached again: no path of one or more transitions leads from a status back to itself. -/
def Acyclic (M : Machine σ) : Prop := ∀ s, ¬ Path M.edges s s

theorem mem_edges {M : Machine σ} {t : Trans σ} (ht : t ∈ M.trans) : (t.src, t.dst) ∈ M.edges :=
  List.mem_map.mpr ⟨t, ht, rfl⟩

theorem closed_edges {M : Machine σ} (hc : Closed M) : Finiteness.Closed M.statuses M.edges := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact hc t ht

theorem path_end_mem {M : Machine σ} (hc : Closed M) {a b : σ} (h : Path M.edges a b) : b ∈ M.statuses := by
  cases h with
  | edge he => exact (closed_edges hc _ he).2
  | step _ he => exact (closed_edges hc _ he).2

/-- The acyclicity check: the machine is closed, and Corollary 1's query finds no status that reaches itself. -/
def acyclicB (M : Machine σ) : Bool := closedB M && acyclicValuesB M.statuses M.edges M.statuses

/-- The check holds exactly when the machine is closed and no status is reached again. -/
theorem acyclicB_iff (M : Machine σ) : acyclicB M = true ↔ Closed M ∧ Acyclic M := by
  simp only [acyclicB, Bool.and_eq_true, closedB_iff]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun s hp => (acyclicValuesB_iff _ _ _ (closed_edges hc)).mp h s (path_end_mem hc hp) hp⟩
  · rintro ⟨hc, ha⟩
    exact ⟨hc, (acyclicValuesB_iff _ _ _ (closed_edges hc)).mpr fun v _ => ha v⟩

/-! ## The largest over a list -/

/-- The largest of g over a list, zero for none. -/
def maxBy {β : Type} (g : β → Nat) : List β → Nat
  | [] => 0
  | b :: l => max (g b) (maxBy g l)

section maxBy
variable {β : Type} {g h : β → Nat}

theorem le_maxBy {l : List β} {b : β} (hb : b ∈ l) : g b ≤ maxBy g l := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    simp only [maxBy]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hb) (Nat.le_max_right _ _)

theorem maxBy_le {l : List β} {c : Nat} (h : ∀ b ∈ l, g b ≤ c) : maxBy g l ≤ c := by
  induction l with
  | nil => simp [maxBy]
  | cons a l ih =>
    simp only [maxBy]
    exact Nat.max_le.mpr ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩

theorem maxBy_mem {l : List β} (hl : l ≠ []) : ∃ b ∈ l, maxBy g l = g b := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [maxBy]
    cases l with
    | nil => exact ⟨a, by simp, by simp [maxBy]⟩
    | cons a' l' =>
      obtain ⟨b, hb, he⟩ := ih (by simp)
      by_cases hab : g a ≤ maxBy g (a' :: l')
      · exact ⟨b, List.mem_cons_of_mem _ hb, by rw [Nat.max_eq_right hab, he]⟩
      · exact ⟨a, by simp, Nat.max_eq_left (by omega)⟩

theorem maxBy_congr {l : List β} (h' : ∀ b ∈ l, g b = h b) : maxBy g l = maxBy h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [maxBy]
    rw [h' a (by simp), ih fun b hb => h' b (by simp [hb])]

theorem maxBy_mono {l : List β} (h' : ∀ b ∈ l, g b ≤ h b) : maxBy g l ≤ maxBy h l :=
  maxBy_le fun b hb => Nat.le_trans (h' b hb) (le_maxBy hb)

end maxBy

/-! ## The rule and its iteration -/

/-- The transitions leaving a status. -/
def outs (M : Machine σ) (s : σ) : List (Trans σ) := M.trans.filter fun t => decide (t.src = s)

theorem mem_outs {M : Machine σ} {s : σ} {t : Trans σ} : t ∈ outs M s ↔ t ∈ M.trans ∧ t.src = s := by
  simp [outs]

/-- The rule, one round: a status's value is the largest, over the transitions leaving it, of the transition's weight
plus its target's value; zero where none leaves. -/
def step (M : Machine σ) (w : Trans σ → Nat) (f : σ → Nat) (s : σ) : Nat :=
  maxBy (fun t => w t + f t.dst) (outs M s)

/-- The rule iterated n rounds from all zero. -/
def rounds (M : Machine σ) (w : Trans σ → Nat) : Nat → σ → Nat
  | 0 => fun _ => 0
  | n + 1 => step M w (rounds M w n)

/-- The forecast: the rule iterated as many rounds as there are statuses. -/
def forecast (M : Machine σ) (w : Trans σ → Nat) : σ → Nat := rounds M w M.statuses.length

variable {M : Machine σ} {w : Trans σ → Nat}

theorem le_step {f : σ → Nat} {t : Trans σ} (ht : t ∈ M.trans) : w t + f t.dst ≤ step M w f t.src :=
  le_maxBy (g := fun t => w t + f t.dst) (mem_outs.mpr ⟨ht, rfl⟩)

theorem step_nil {f : σ → Nat} {s : σ} (h : outs M s = []) : step M w f s = 0 := by
  simp [step, h, maxBy]

/-- Monotone: a larger assignment gives no smaller round. -/
theorem step_mono {f g : σ → Nat} (h : ∀ s, f s ≤ g s) (s : σ) : step M w f s ≤ step M w g s :=
  maxBy_mono fun t _ => Nat.add_le_add_left (h t.dst) _

theorem step_congr {f g : σ → Nat} {s : σ} (h : ∀ t ∈ outs M s, f t.dst = g t.dst) :
    step M w f s = step M w g s :=
  maxBy_congr fun t ht => by rw [h t ht]

/-- Inflationary along the iteration: each round gives every status at least what the round before gave it. -/
theorem rounds_rise : ∀ n s, rounds M w n s ≤ rounds M w (n + 1) s
  | 0, _ => Nat.zero_le _
  | n + 1, s => step_mono (rounds_rise n) s

/-- The least fixed point, without acyclicity: every round lies below any assignment the rule cannot raise. -/
theorem rounds_le_closed {g : σ → Nat} (hg : ∀ s, step M w g s ≤ g s) : ∀ n s, rounds M w n s ≤ g s
  | 0, _ => Nat.zero_le _
  | n + 1, s => Nat.le_trans (step_mono (rounds_le_closed hg n) s) (hg s)

theorem forecast_least {g : σ → Nat} (hg : ∀ s, step M w g s ≤ g s) (s : σ) : forecast M w s ≤ g s :=
  rounds_le_closed hg _ s

/-! ## Paths -/

/-- ts is a path from s: each transition is the machine's, the first leaves s, each next one leaves the status the one
before enters. -/
def IsPath (M : Machine σ) : σ → List (Trans σ) → Prop
  | _, [] => True
  | s, t :: ts => t ∈ M.trans ∧ t.src = s ∧ IsPath M t.dst ts

/-- Where a path from s ends. -/
def endOf : σ → List (Trans σ) → σ
  | s, [] => s
  | _, t :: ts => endOf t.dst ts

/-- A path's total weight. -/
def total (w : Trans σ → Nat) : List (Trans σ) → Nat
  | [] => 0
  | t :: ts => w t + total w ts

/-- The statuses a path from s stands at, s first. -/
def visited : σ → List (Trans σ) → List σ
  | s, [] => [s]
  | s, t :: ts => s :: visited t.dst ts

theorem isPath_append {s : σ} {p q : List (Trans σ)} :
    IsPath M s (p ++ q) ↔ IsPath M s p ∧ IsPath M (endOf s p) q := by
  induction p generalizing s with
  | nil => simp [IsPath, endOf]
  | cons t p ih => simp only [List.cons_append, IsPath, endOf, ih, and_assoc]

theorem endOf_append {s : σ} {p q : List (Trans σ)} : endOf s (p ++ q) = endOf (endOf s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons t p ih => exact ih

theorem total_append {p q : List (Trans σ)} : total w (p ++ q) = total w p + total w q := by
  induction p with
  | nil => simp [total]
  | cons t p ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem path_cons_edge {E : List (σ × σ)} {a b c : σ} (he : (a, b) ∈ E) (h : Path E b c) : Path E a c := by
  induction h with
  | edge h' => exact Path.step (Path.edge he) h'
  | step _ h' ih => exact Path.step ih h'

/-- A status a path visits is where it started or one its start reaches. -/
theorem visited_reach {s x : σ} {ts : List (Trans σ)} (hp : IsPath M s ts) (hx : x ∈ visited s ts) :
    x = s ∨ Path M.edges s x := by
  induction ts generalizing s with
  | nil => simp [visited] at hx; exact Or.inl hx
  | cons t ts ih =>
    obtain ⟨ht, hs, hp⟩ := hp
    simp only [visited, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · right
      subst hs
      rcases ih hp hx with rfl | h
      · exact Path.edge (mem_edges ht)
      · exact path_cons_edge (mem_edges ht) h

/-- On an acyclic machine a path visits no status twice. -/
theorem visited_nodup (ha : Acyclic M) {s : σ} {ts : List (Trans σ)} (hp : IsPath M s ts) :
    (visited s ts).Nodup := by
  induction ts generalizing s with
  | nil => simp [visited]
  | cons t ts ih =>
    obtain ⟨ht, hs, hp'⟩ := hp
    simp only [visited, List.nodup_cons]
    refine ⟨fun hin => ?_, ih hp'⟩
    subst hs
    rcases visited_reach hp' hin with h | h
    · have he := mem_edges ht
      rw [← h] at he
      exact ha t.src (Path.edge he)
    · exact ha t.src (path_cons_edge (mem_edges ht) h)

theorem visited_length {s : σ} {ts : List (Trans σ)} : (visited s ts).length = ts.length + 1 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simp [visited, ih]

theorem visited_sub (hc : Closed M) {s : σ} {ts : List (Trans σ)} (hs : s ∈ M.statuses) (hp : IsPath M s ts) :
    ∀ x ∈ visited s ts, x ∈ M.statuses := by
  induction ts generalizing s with
  | nil => intro x hx; simp [visited] at hx; subst hx; exact hs
  | cons t ts ih =>
    obtain ⟨ht, _, hp'⟩ := hp
    intro x hx
    simp only [visited, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hs
    · exact ih (hc t ht).2 hp' x hx

/-- Paths are short: on a closed acyclic machine a path of one or more transitions has fewer transitions than there
are statuses. -/
theorem path_length_lt (hc : Closed M) (ha : Acyclic M) {s : σ} {ts : List (Trans σ)} (hp : IsPath M s ts)
    (hne : ts ≠ []) : ts.length < M.statuses.length := by
  have hs : s ∈ M.statuses := by
    cases ts with
    | nil => exact absurd rfl hne
    | cons t _ => obtain ⟨ht, hs, _⟩ := hp; rw [← hs]; exact (hc t ht).1
  have := (visited_nodup ha hp).length_le_of_subset (fun x hx => visited_sub hc hs hp x hx)
  rw [visited_length] at this
  omega

/-- Every path from s has at most n transitions. -/
def Height (M : Machine σ) (s : σ) (n : Nat) : Prop := ∀ ts, IsPath M s ts → ts.length ≤ n

theorem Height.mono {s : σ} {n m : Nat} (h : Height M s n) (hnm : n ≤ m) : Height M s m :=
  fun ts hp => Nat.le_trans (h ts hp) hnm

theorem Height.next {s : σ} {n : Nat} {t : Trans σ} (h : Height M s (n + 1)) (ht : t ∈ outs M s) :
    Height M t.dst n := by
  intro ts hp
  have := h (t :: ts) ⟨(mem_outs.mp ht).1, (mem_outs.mp ht).2, hp⟩
  simp at this
  omega

theorem Height.leaf {s : σ} (h : Height M s 0) : outs M s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have := h [t] ⟨(mem_outs.mp ht).1, (mem_outs.mp ht).2, trivial⟩
  simp at this

/-- On a closed acyclic machine every status has height below the number of statuses. -/
theorem height_acyclic (hc : Closed M) (ha : Acyclic M) (s : σ) : Height M s (M.statuses.length - 1) := by
  intro ts hp
  cases ts with
  | nil => exact Nat.zero_le _
  | cons t ts' =>
    have := path_length_lt hc ha hp (by simp)
    omega

/-! ## Extended finiteness: the iteration settles within |statuses| rounds -/

/-- A status all of whose paths have at most n transitions is settled after n rounds. -/
theorem rounds_settle : ∀ (n : Nat) (s : σ), Height M s n → rounds M w (n + 1) s = rounds M w n s
  | 0, s, h => by simp [rounds, step_nil (Height.leaf h)]
  | n + 1, s, h => by
    show step M w (rounds M w (n + 1)) s = step M w (rounds M w n) s
    exact step_congr fun t ht => rounds_settle n t.dst (h.next ht)

/-- And stays settled. -/
theorem rounds_stable {s : σ} {n : Nat} (h : Height M s n) : ∀ m, n ≤ m → rounds M w m s = rounds M w n s := by
  intro m hm
  induction m with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm; rfl
    · rw [rounds_settle m s (h.mono (by omega)), ih (by omega)]

/-- Every round from the height on is the forecast. -/
theorem rounds_eq_forecast (hc : Closed M) (ha : Acyclic M) {m : Nat} (hm : M.statuses.length - 1 ≤ m) (s : σ) :
    rounds M w m s = forecast M w s := by
  have h := height_acyclic hc ha s
  rw [rounds_stable h m hm, forecast]
  exact (rounds_stable h _ (Nat.sub_le _ _)).symm

/-- Extended finiteness, the fixed point: on a closed acyclic machine the forecast, reached within |statuses| rounds,
is a fixed point of the rule. -/
theorem forecast_fixed (hc : Closed M) (ha : Acyclic M) (s : σ) : step M w (forecast M w) s = forecast M w s :=
  rounds_eq_forecast hc ha (m := M.statuses.length + 1) (by omega) s

/-- Two fixed points agree at every status of bounded height. -/
theorem fixed_agree {g h : σ → Nat} (hg : ∀ s, step M w g s = g s) (hh : ∀ s, step M w h s = h s) :
    ∀ (n : Nat) (s : σ), Height M s n → g s = h s
  | 0, s, hs => by rw [← hg s, ← hh s, step_nil (Height.leaf hs), step_nil (Height.leaf hs)]
  | n + 1, s, hs => by
    rw [← hg s, ← hh s]
    exact step_congr fun t ht => fixed_agree hg hh n t.dst (hs.next ht)

/-- Extended finiteness, uniqueness: on a closed acyclic machine the forecast is the rule's only fixed point. -/
theorem fixed_unique (hc : Closed M) (ha : Acyclic M) {g : σ → Nat} (hg : ∀ s, step M w g s = g s) (s : σ) :
    g s = forecast M w s :=
  fixed_agree hg (forecast_fixed hc ha) _ s (height_acyclic hc ha s)

/-! ## The heaviest path -/

/-- A path of at most n transitions weighs at most the n-th round. -/
theorem total_le_rounds : ∀ (n : Nat) (s : σ) (ts : List (Trans σ)), IsPath M s ts → ts.length ≤ n →
    total w ts ≤ rounds M w n s
  | _, _, [], _, _ => Nat.zero_le _
  | 0, _, _ :: _, _, hl => by simp at hl
  | n + 1, s, t :: ts, ⟨ht, hs, hp⟩, hl => by
    simp only [List.length_cons] at hl
    have ih := total_le_rounds n t.dst ts hp (by omega)
    show w t + total w ts ≤ step M w (rounds M w n) s
    rw [← hs]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (le_step ht)

/-- Every path weighs at most the forecast. -/
theorem path_le_forecast (hc : Closed M) (ha : Acyclic M) {s : σ} {ts : List (Trans σ)} (hp : IsPath M s ts) :
    total w ts ≤ forecast M w s :=
  total_le_rounds _ s ts hp (Nat.le_trans (height_acyclic hc ha s ts hp) (Nat.sub_le _ _))

/-- Some path to a status no transition leaves weighs exactly the round, where the height is within it. -/
theorem rounds_attained : ∀ (n : Nat) (s : σ), Height M s n →
    ∃ ts, IsPath M s ts ∧ outs M (endOf s ts) = [] ∧ total w ts = rounds M w n s
  | 0, s, h => ⟨[], trivial, Height.leaf h, rfl⟩
  | n + 1, s, h => by
    by_cases ho : outs M s = []
    · exact ⟨[], trivial, ho, by simp [rounds, step_nil ho, total]⟩
    · obtain ⟨t, ht, he⟩ := maxBy_mem (g := fun t => w t + rounds M w n t.dst) ho
      obtain ⟨ts, hp, hend, htot⟩ := rounds_attained n t.dst (h.next ht)
      refine ⟨t :: ts, ⟨(mem_outs.mp ht).1, (mem_outs.mp ht).2, hp⟩, hend, ?_⟩
      show w t + total w ts = step M w (rounds M w n) s
      rw [htot]; exact he.symm

/-- The forecast is attained: some path from s to a status no transition leaves weighs exactly it. -/
theorem forecast_attained (hc : Closed M) (ha : Acyclic M) (s : σ) :
    ∃ ts, IsPath M s ts ∧ outs M (endOf s ts) = [] ∧ total w ts = forecast M w s :=
  rounds_attained _ s ((height_acyclic hc ha s).mono (Nat.sub_le _ _))

/-- So it is the least bound: anything every path to an end weighs at most is at least the forecast. -/
theorem forecast_least_bound (hc : Closed M) (ha : Acyclic M) {s : σ} {b : Nat}
    (h : ∀ ts, IsPath M s ts → outs M (endOf s ts) = [] → total w ts ≤ b) : forecast M w s ≤ b := by
  obtain ⟨ts, hp, hend, htot⟩ := forecast_attained (w := w) hc ha s
  rw [← htot]; exact h ts hp hend

/-- The paths from s of at most n transitions, listed. -/
def pathsUpTo (M : Machine σ) : Nat → σ → List (List (Trans σ))
  | 0, _ => [[]]
  | n + 1, s => [] :: (outs M s).flatMap fun t => (pathsUpTo M n t.dst).map (t :: ·)

theorem mem_pathsUpTo : ∀ {n : Nat} {s : σ} {ts : List (Trans σ)},
    ts ∈ pathsUpTo M n s ↔ IsPath M s ts ∧ ts.length ≤ n
  | 0, s, [] => by simp [pathsUpTo, IsPath]
  | 0, s, t :: ts => by simp [pathsUpTo]
  | n + 1, s, [] => by simp [pathsUpTo, IsPath]
  | n + 1, s, t :: ts => by
    simp only [pathsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map, IsPath, List.length_cons]
    constructor
    · rintro (h | ⟨t', ht', q, hq, he⟩)
      · exact absurd h (by simp)
      · simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := (mem_pathsUpTo.mp hq)
        exact ⟨⟨(mem_outs.mp ht').1, (mem_outs.mp ht').2, this.1⟩, by omega⟩
    · rintro ⟨⟨ht, hs, hp⟩, hl⟩
      exact Or.inr ⟨t, mem_outs.mpr ⟨ht, hs⟩, ts, mem_pathsUpTo.mpr ⟨hp, by omega⟩, rfl⟩

/-- Every path from s: those of at most |statuses| transitions. -/
def paths (M : Machine σ) (s : σ) : List (List (Trans σ)) := pathsUpTo M M.statuses.length s

/-- Paths are finitely many: on a closed acyclic machine the list holds every path from s, and nothing else. -/
theorem mem_paths (hc : Closed M) (ha : Acyclic M) {s : σ} {ts : List (Trans σ)} :
    ts ∈ paths M s ↔ IsPath M s ts :=
  ⟨fun h => (mem_pathsUpTo.mp h).1,
   fun h => mem_pathsUpTo.mpr ⟨h, Nat.le_trans (height_acyclic hc ha s ts h) (Nat.sub_le _ _)⟩⟩

/-- The heaviest path from s to a status no transition leaves: the largest weight over the listed paths that end
there. -/
def heaviest (M : Machine σ) (w : Trans σ → Nat) (s : σ) : Nat :=
  maxBy (total w) ((paths M s).filter fun ts => (outs M (endOf s ts)).isEmpty)

/-- The forecast is the heaviest path: the maximum, over every path from s to a status no transition leaves, of its
weight. -/
theorem forecast_eq_heaviest (hc : Closed M) (ha : Acyclic M) (s : σ) : forecast M w s = heaviest M w s := by
  apply Nat.le_antisymm
  · obtain ⟨ts, hp, hend, htot⟩ := forecast_attained (w := w) hc ha s
    rw [← htot]
    apply le_maxBy
    simp only [List.mem_filter, List.isEmpty_iff]
    exact ⟨(mem_paths hc ha).mpr hp, hend⟩
  · apply maxBy_le
    intro ts hts
    exact path_le_forecast hc ha ((mem_paths hc ha).mp (List.mem_filter.mp hts).1)

/-! ## Lemma 1's terms: the values the rule introduces are finitely many candidates -/

/-- Every value a round gives a status is the weight of a path from it of at most as many transitions as rounds. -/
theorem rounds_mem_paths : ∀ (n : Nat) (s : σ), ∃ ts ∈ pathsUpTo M n s, total w ts = rounds M w n s
  | 0, s => ⟨[], by simp [pathsUpTo], rfl⟩
  | n + 1, s => by
    by_cases ho : outs M s = []
    · exact ⟨[], by simp [pathsUpTo], by simp [rounds, step_nil ho, total]⟩
    · obtain ⟨t, ht, he⟩ := maxBy_mem (g := fun t => w t + rounds M w n t.dst) ho
      obtain ⟨ts, hts, htot⟩ := rounds_mem_paths n t.dst
      refine ⟨t :: ts, ?_, ?_⟩
      · simp only [pathsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨t, ht, ts, hts, rfl⟩
      · show w t + total w ts = step M w (rounds M w n) s
        rw [htot]; exact he.symm

/-- The candidate facts: a status and the weight of a path from it. Finite, listed. -/
def cands (M : Machine σ) (w : Trans σ → Nat) : List (σ × Nat) :=
  M.statuses.flatMap fun s => (paths M s).map fun ts => (s, total w ts)

/-- Bounded: on a closed acyclic machine every round's value at a status is among the candidates, fixed in advance. -/
theorem rounds_mem_cands (hc : Closed M) (ha : Acyclic M) (n : Nat) {s : σ} (hs : s ∈ M.statuses) :
    (s, rounds M w n s) ∈ cands M w := by
  obtain ⟨ts, hts, htot⟩ := rounds_mem_paths (w := w) n s
  simp only [cands, List.mem_flatMap, List.mem_map]
  exact ⟨s, hs, ts, (mem_paths hc ha).mpr (mem_pathsUpTo.mp hts).1, by rw [htot]⟩

/-! ## Lemma 1 itself, over those candidates

The facts 'a path from s weighs v', derived by the rule 'a status of the machine weighs zero; s weighs a transition's
weight plus v where the transition leaves s and its target weighs v'. The rule introduces a value and reads itself, so
Lemma 1's stated hypothesis fails; but kept to the candidates, which acyclicity makes finite, it is an Operator in
Lemma 1's sense, and Lemma 1 (lfp_spec) gives its least fixed point within |cands| rounds. The candidates bite on
nothing: the least fixed point holds every path's weight (weighs_iff), and the forecast is its largest at s
(forecast_eq_weighs). -/

/-- One round of the weighs rule, kept to the candidates. -/
def weighsRule (M : Machine σ) (w : Trans σ → Nat) (P : List (σ × Nat)) : List (σ × Nat) :=
  (M.statuses.map (fun s => (s, 0)) ++
    P.flatMap fun (f : σ × Nat) => (M.trans.filter fun (t : Trans σ) => decide (t.dst = f.1)).map
      fun (t : Trans σ) => (t.src, w t + f.2)).filter fun x => decide (x ∈ cands M w)

theorem weighsRule_mono (M : Machine σ) (w : Trans σ → Nat) :
    ∀ s t, Sub s t → Sub (weighsRule M w s) (weighsRule M w t) := by
  intro s t h x hx
  simp only [weighsRule, List.mem_filter, List.mem_append, List.mem_flatMap, decide_eq_true_eq] at hx ⊢
  obtain ⟨hx | ⟨f, hf, hxf⟩, hU⟩ := hx
  · exact ⟨Or.inl hx, hU⟩
  · exact ⟨Or.inr ⟨f, h f hf, hxf⟩, hU⟩

theorem weighsRule_bounded (M : Machine σ) (w : Trans σ → Nat) : ∀ s, Sub (weighsRule M w s) (cands M w) := by
  intro s x hx
  simp only [weighsRule, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

/-- The weighs rule as Lemma 1's Operator over the finite candidates: inflationary, monotone, bounded. -/
def weighsOp (M : Machine σ) (w : Trans σ → Nat) : Operator (cands M w) :=
  ofRule (cands M w) (weighsRule M w) (weighsRule_mono M w) (weighsRule_bounded M w)

/-- Its least fixed point, by Lemma 1's iteration from nothing, within |cands| rounds. -/
def weighs (M : Machine σ) (w : Trans σ → Nat) : List (σ × Nat) := lfp (weighsOp M w) []

theorem mem_cands (hc : Closed M) (ha : Acyclic M) {s : σ} {v : Nat} :
    (s, v) ∈ cands M w ↔ s ∈ M.statuses ∧ ∃ ts, IsPath M s ts ∧ total w ts = v := by
  simp only [cands, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', ts, hts, rfl, rfl⟩
    exact ⟨hs', ts, (mem_paths hc ha).mp hts, rfl⟩
  · rintro ⟨hs, ts, hp, rfl⟩
    exact ⟨s, hs, ts, (mem_paths hc ha).mpr hp, rfl, rfl⟩

/-- Lemma 1's least fixed point of the weighs rule holds exactly the weights of the paths from the machine's
statuses. -/
theorem weighs_iff (hc : Closed M) (ha : Acyclic M) {s : σ} {v : Nat} :
    (s, v) ∈ weighs M w ↔ s ∈ M.statuses ∧ ∃ ts, IsPath M s ts ∧ total w ts = v := by
  have hspec := lfp_spec (weighsOp M w) [] (fun _ h => by simp at h)
  constructor
  · intro h
    exact (mem_cands hc ha).mp (hspec.2.2.1 _ h)
  · rintro ⟨hs, ts, hp, rfl⟩
    have hstep : ∀ x, x ∈ weighsRule M w (weighs M w) → x ∈ weighs M w :=
      fun x hx => hspec.1 x (List.mem_append.mpr (Or.inr hx))
    induction ts generalizing s with
    | nil =>
      apply hstep
      simp only [weighsRule, List.mem_filter, List.mem_append, List.mem_map, decide_eq_true_eq]
      exact ⟨Or.inl ⟨s, hs, rfl⟩, (mem_cands hc ha).mpr ⟨hs, [], trivial, rfl⟩⟩
    | cons t q ih =>
      obtain ⟨ht, hts, hq⟩ := hp
      have hd := ih (hc t ht).2 hq
      apply hstep
      simp only [weighsRule, List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
      refine ⟨Or.inr ⟨(t.dst, total w q), hd, t, ⟨ht, rfl⟩, ?_⟩, ?_⟩
      · rw [hts]; rfl
      · exact (mem_cands hc ha).mpr ⟨hs, t :: q, ⟨ht, hts, hq⟩, rfl⟩

/-- The forecast is the largest weight Lemma 1's least fixed point gives a status. -/
theorem forecast_eq_weighs (hc : Closed M) (ha : Acyclic M) {s : σ} (hs : s ∈ M.statuses) :
    forecast M w s = maxBy Prod.snd ((weighs M w).filter fun x => decide (x.1 = s)) := by
  apply Nat.le_antisymm
  · obtain ⟨ts, hp, _, htot⟩ := forecast_attained (w := w) hc ha s
    rw [← htot]
    exact le_maxBy (g := Prod.snd) (b := (s, total w ts))
      (List.mem_filter.mpr ⟨(weighs_iff hc ha).mpr ⟨hs, ts, hp, rfl⟩, by simp⟩)
  · apply maxBy_le
    rintro ⟨s', v⟩ hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨hmem, rfl⟩ := hx
    obtain ⟨_, ts, hp, rfl⟩ := (weighs_iff hc ha).mp hmem
    exact path_le_forecast hc ha hp

/-! ## A cycle of positive weight -/

/-- Along a path, an assignment the rule cannot raise falls by at least the path's weight. -/
theorem closed_path {g : σ → Nat} (hg : ∀ s, step M w g s ≤ g s) :
    ∀ {s : σ} {ts : List (Trans σ)}, IsPath M s ts → total w ts + g (endOf s ts) ≤ g s
  | _, [], _ => by simp [total, endOf]
  | s, t :: ts, ⟨ht, hs, hp⟩ => by
    have ih := closed_path hg hp
    have := le_step (w := w) (f := g) ht
    rw [hs] at this
    have := hg s
    simp only [total, endOf]
    omega

/-- On a cycle of positive weight, no assignment is closed under the rule: the values it introduces climb without end.
This is the case Lemma 1's hypothesis excludes. -/
theorem no_closed_on_cycle {s : σ} {ts : List (Trans σ)} (hp : IsPath M s ts) (hend : endOf s ts = s)
    (hw : 0 < total w ts) (g : σ → Nat) : ¬ ∀ s, step M w g s ≤ g s := by
  intro hg
  have := closed_path hg hp
  rw [hend] at this
  omega

/-! ## Soundness over runs -/

/-- A run: the transitions taken, each with what it actually cost or took. -/
abbrev Run (σ : Type) := List (Trans σ × Nat)

/-- What a run spent. -/
def spent : Run σ → Nat
  | [] => 0
  | (_, a) :: r => a + spent r

/-- Each actual is at most its transition's estimate. -/
def Within (w : Trans σ → Nat) (r : Run σ) : Prop := ∀ x ∈ r, x.2 ≤ w x.1

theorem spent_le_total {r : Run σ} (h : Within w r) : spent r ≤ total w (r.map Prod.fst) := by
  induction r with
  | nil => simp [spent, total]
  | cons x r ih =>
    simp only [spent, List.map_cons, total]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem spent_append {r₁ r₂ : Run σ} : spent (r₁ ++ r₂) = spent r₁ + spent r₂ := by
  induction r₁ with
  | nil => simp [spent]
  | cons x r ih => simp only [List.cons_append, spent, ih, Nat.add_assoc]

/-- Soundness of the calculation: a run from s, each actual at most its transition's estimate, totals at most the
forecast from s. -/
theorem run_sound (hc : Closed M) (ha : Acyclic M) {s : σ} {r : Run σ} (hp : IsPath M s (r.map Prod.fst))
    (hw : Within w r) : spent r ≤ forecast M w s :=
  Nat.le_trans (spent_le_total hw) (path_le_forecast hc ha hp)

/-- For cost. -/
theorem run_cost_sound (hc : Closed M) (ha : Acyclic M) {s : σ} {r : Run σ} (hp : IsPath M s (r.map Prod.fst))
    (hw : Within Trans.cost r) : spent r ≤ forecast M Trans.cost s :=
  run_sound hc ha hp hw

/-- For latency. -/
theorem run_latency_sound (hc : Closed M) (ha : Acyclic M) {s : σ} {r : Run σ} (hp : IsPath M s (r.map Prod.fst))
    (hw : Within Trans.latency r) : spent r ≤ forecast M Trans.latency s :=
  run_sound hc ha hp hw

/-! ## Composition -/

/-- Through a status: a path so far plus the forecast where it stands is at most the forecast where it started. -/
theorem through (hc : Closed M) (ha : Acyclic M) {s : σ} {p : List (Trans σ)} (hp : IsPath M s p) :
    total w p + forecast M w (endOf s p) ≤ forecast M w s := by
  obtain ⟨q, hq, _, htot⟩ := forecast_attained (w := w) hc ha (endOf s p)
  have := path_le_forecast (w := w) hc ha (isPath_append.mpr ⟨hp, hq⟩)
  rw [total_append, htot] at this
  exact this

/-- A run is bounded by what it has spent so far plus the forecast where it now stands. -/
theorem run_through (hc : Closed M) (ha : Acyclic M) {s : σ} {r₁ r₂ : Run σ}
    (hp : IsPath M s ((r₁ ++ r₂).map Prod.fst)) (hw : Within w (r₁ ++ r₂)) :
    spent (r₁ ++ r₂) ≤ spent r₁ + forecast M w (endOf s (r₁.map Prod.fst)) := by
  rw [List.map_append, isPath_append] at hp
  rw [spent_append]
  exact Nat.add_le_add_left (run_sound hc ha hp.2 fun x hx => hw x (List.mem_append_right _ hx)) _

section Nested
variable {τ : Type} [DecidableEq τ]

/-- A transition weighed with the stay in the status it enters. -/
def withStay (w : Trans σ → Nat) (stay : σ → Nat) (t : Trans σ) : Nat := w t + stay t.dst

/-- What a status's sub-machine contributes as its stay: the sub-machine's forecast from its initial status. A status
with no sub-machine is given one with no transitions, whose forecast is zero. -/
def subStay (sub : σ → Machine τ × τ) (v : Trans τ → Nat) (s : σ) : Nat := forecast (sub s).1 v (sub s).2

/-- A nested run: each step a transition of the machine, what it actually cost or took, and the run of the
sub-machine of the status it enters. -/
abbrev NestedRun (σ τ : Type) := List (Trans σ × Nat × Run τ)

def nestedSpent : NestedRun σ τ → Nat
  | [] => 0
  | (_, a, r) :: rest => a + spent r + nestedSpent rest

/-- The nested run read as a run of the machine, each step's actual being its own and its stay's. -/
def flatten (r : NestedRun σ τ) : Run σ := r.map fun x => (x.1, x.2.1 + spent x.2.2)

theorem nestedSpent_flatten (r : NestedRun σ τ) : nestedSpent r = spent (flatten r) := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [nestedSpent, flatten, spent, ih] at *

/-- Forecasts compose: where each status's stay is a run of its sub-machine, the nested run from s, its stay at s
included, totals at most s's stay forecast plus the machine's forecast with each transition weighed with the
sub-machine forecast of the status it enters. -/
theorem nested_sound (hc : Closed M) (ha : Acyclic M) {sub : σ → Machine τ × τ} {v : Trans τ → Nat}
    (hsub : ∀ u, Closed (sub u).1 ∧ Acyclic (sub u).1) {s : σ} (r₀ : Run τ) (r : NestedRun σ τ)
    (h₀ : IsPath (sub s).1 (sub s).2 (r₀.map Prod.fst)) (h₀w : Within v r₀)
    (hp : IsPath M s (r.map Prod.fst))
    (hr : ∀ x ∈ r, x.2.1 ≤ w x.1 ∧ IsPath (sub x.1.dst).1 (sub x.1.dst).2 (x.2.2.map Prod.fst) ∧ Within v x.2.2) :
    spent r₀ + nestedSpent r ≤ subStay sub v s + forecast M (withStay w (subStay sub v)) s := by
  apply Nat.add_le_add (run_sound (hsub s).1 (hsub s).2 h₀ h₀w)
  rw [nestedSpent_flatten]
  apply run_sound hc ha
  · have he : (flatten r).map Prod.fst = r.map Prod.fst := by simp [flatten, List.map_map, Function.comp_def]
    rw [he]; exact hp
  · intro y hy
    simp only [flatten, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨h1, h2, h3⟩ := hr x hx
    exact Nat.add_le_add h1 (run_sound (hsub _).1 (hsub _).2 h2 h3)

end Nested

/-! ## Exhibits -/

/-- A request: received (0) branches to a quick review (1) or a full review (2), the branches join at approved (3),
and two transitions, a slow one and a dear one, lead on to done (4). -/
def request : Machine Nat where
  statuses := [0, 1, 2, 3, 4]
  trans := [⟨0, 1, 5, 10⟩, ⟨0, 2, 20, 100⟩, ⟨1, 3, 1, 5⟩, ⟨2, 3, 2, 50⟩, ⟨3, 4, 3, 1⟩, ⟨3, 4, 7, 0⟩]

set_option maxRecDepth 20000 in
example : acyclicB request = true := by decide
/-- The heaviest path is the longer branch: the full review, then the dearer (for cost) or slower (for latency) of
the two last transitions. -/
example : forecast request Trans.cost 0 = 29 := by decide
example : forecast request Trans.latency 0 = 151 := by decide
example : heaviest request Trans.cost 0 = 29 := by decide
example : forecast request Trans.cost 1 = 8 := by decide
example : forecast request Trans.cost 4 = 0 := by decide
/-- Settled at its height, within the number of statuses: the longest path from received has three transitions. -/
example : rounds request Trans.latency 3 0 = 151 ∧ rounds request Trans.latency 2 0 = 150 := by decide

/-- The full review (2) has a sub-machine of its own: drafted (0) to checked (1) to signed (2), or drafted straight to
signed; every other status has none. -/
def review : Machine Nat where
  statuses := [0, 1, 2]
  trans := [⟨0, 1, 4, 30⟩, ⟨1, 2, 1, 10⟩, ⟨0, 2, 2, 5⟩]

def requestSub (s : Nat) : Machine Nat × Nat := if s = 2 then (review, 0) else (⟨[0], []⟩, 0)

example : subStay requestSub Trans.cost 2 = 5 ∧ subStay requestSub Trans.cost 1 = 0 := by decide
/-- Composed: the full review's branch now weighs its own sub-machine's forecast besides, 20 + 5 + 2 + 7. -/
example : forecast request (withStay Trans.cost (subStay requestSub Trans.cost)) 0 = 34 := by decide

/-- A machine where a status is reached again: refused by the check. -/
def loop : Machine Nat where
  statuses := [0, 1]
  trans := [⟨0, 1, 1, 1⟩, ⟨1, 0, 1, 1⟩]

set_option maxRecDepth 20000 in
example : acyclicB loop = false := by decide
/-- And its rounds never settle. -/
example : rounds loop Trans.cost 2 0 = 2 ∧ rounds loop Trans.cost 3 0 = 3 := by decide

end Forecast
