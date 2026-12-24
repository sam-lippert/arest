import LambdaHost.Core.Serve
import LambdaHost.Core.GuardImpact

/- The walk of the kernel's snapshot (k:walk), which reads facts that say no Status: a fold of each machine over all the
triggers of a population. A store applies each trigger once, when it arrives (Moves). The walk is local to a subject,
for fixed machines and two filed populations. -/
namespace Core.Serve

/-- Project the machine role only after all guards hold for one event.
The transition identifier addresses the live guard declarations. -/
def walkPlayers (P : List Fact) (st : Step) : List String :=
  P.filterMap fun f =>
    if f.1 == st.k && Guard.permits P st.tr f then f.2[st.pos - 1]? else none

/-- Separate current rows from passage rows. Where the readings
declare passages, a subject with no passage gets its initial Status from the
ordinary rules. A loop back to the start still counts as a move. -/
def walkRows (cur passed x : String) (r : String × List String) : List Fact × List Fact :=
  let current := if passed.isEmpty || !r.2.isEmpty then [(cur, [x, r.1])] else []
  let history := if passed.isEmpty then [] else r.2.map fun t => (passed, [x, t])
  (current, history)

/-- For each machine, emit its instances' current rows followed by their
passages. Without a passage relation, emit every member's current Status. -/
def walk (ik cur : String) (ms : List Machine) (P : List Fact) (passed : String := "") : List Fact :=
  ms.flatMap fun m =>
    -- theta:dedup retains the last occurrence of a repeated membership.
    let xs := (P.filterMap fun f => if f.1 == ik && f.2[1]? == some m.ty then f.2[0]? else none).reverse.eraseDups.reverse
    let trig : List (Step × List String) := m.steps.map fun st =>
      (st, walkPlayers P st)
    let rows := xs.map fun x =>
      let r := trig.foldl (fun (s, ts) (st, ps) =>
        if s == st.src && ps.contains x then (st.dst, st.tr :: ts) else (s, ts)) (m.start, [])
      walkRows cur passed x r
    rows.flatMap Prod.fst ++ rows.flatMap Prod.snd

def walkMembers (ik : String) (P : List Fact) (m : Machine) : List String :=
  P.filterMap fun f => if f.1 == ik && f.2[1]? == some m.ty then f.2[0]? else none

/-- The inner fold of walk, including the passed transitions. -/
def walkFold (P : List Fact) (x : String) (steps : List Step) (start : String × List String) :=
  (steps.map fun st => (st, walkPlayers P st)).foldl (fun (s, ts) (st, ps) =>
    if s == st.src && ps.contains x then (st.dst, st.tr :: ts) else (s, ts)) start

theorem walkFold_congr {P Q : List Fact} {x : String} {steps : List Step}
    (h : ∀ st ∈ steps, x ∈ walkPlayers P st ↔ x ∈ walkPlayers Q st) (start : String × List String) :
    walkFold P x steps start = walkFold Q x steps start := by
  induction steps generalizing start with
  | nil => rfl
  | cons st steps ih =>
    obtain ⟨s, ts⟩ := start
    have hit := h st (by simp)
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [walkFold, List.map_cons, List.foldl_cons, Bool.and_eq_true, List.contains_iff_mem, hit] at tail ⊢
    exact tail _

private theorem walkRows_mem (cur passed x : String) (r : String × List String) (f : Fact) :
    (f ∈ (walkRows cur passed x r).1 ∨ f ∈ (walkRows cur passed x r).2) ↔
      ((passed.isEmpty = true ∨ r.2 ≠ []) ∧ f = (cur, [x, r.1])) ∨
      (passed.isEmpty = false ∧ ∃ tr ∈ r.2, f = (passed, [x, tr])) := by
  cases h : passed.isEmpty <;> cases hr : r.2 <;>
    simp [walkRows, h, hr, eq_comm]

private theorem walk_mem (ik cur passed x : String) (ms : List Machine) (P : List Fact) (f : Fact)
    (hx : f.2.head? = some x) :
    f ∈ walk ik cur ms P passed ↔ ∃ m ∈ ms, x ∈ walkMembers ik P m ∧
      let r := walkFold P x m.steps (m.start, [])
      (f ∈ (walkRows cur passed x r).1 ∨ f ∈ (walkRows cur passed x r).2) := by
  change f ∈ (ms.flatMap fun m =>
    let rows := (walkMembers ik P m).reverse.eraseDups.reverse.map fun y =>
      walkRows cur passed y (walkFold P y m.steps (m.start, []))
    rows.flatMap Prod.fst ++ rows.flatMap Prod.snd) ↔ _
  simp only [List.mem_flatMap, List.mem_append, List.flatMap_map, List.mem_reverse, List.mem_eraseDups]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨y, hy, hf⟩ : ∃ y ∈ walkMembers ik P m,
        let r := walkFold P y m.steps (m.start, [])
        (f ∈ (walkRows cur passed y r).1 ∨ f ∈ (walkRows cur passed y r).2) := by
      rcases h with ⟨y, hy, hf⟩ | ⟨y, hy, hf⟩
      · exact ⟨y, hy, .inl hf⟩
      · exact ⟨y, hy, .inr hf⟩
    have he : y = x := by
      rcases (walkRows_mem _ _ _ _ _).mp hf with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;>
        rw [eq] at hx <;> exact Option.some.inj hx
    subst y
    exact ⟨m, hm, hy, hf⟩
  · rintro ⟨m, hm, hy, hf | hf⟩
    · exact ⟨m, hm, .inl ⟨x, hy, hf⟩⟩
    · exact ⟨m, hm, .inr ⟨x, hy, hf⟩⟩

/-- Preserving one subject's memberships and guard-qualified triggers suffices to reuse every
status and passed-transition row of that subject, regardless of changes to other players. -/
theorem walk_subject {ik cur passed x : String} {ms : List Machine} {P Q : List Fact}
    (members : ∀ m ∈ ms, x ∈ walkMembers ik P m ↔ x ∈ walkMembers ik Q m)
    (events : ∀ m ∈ ms, ∀ st ∈ m.steps, x ∈ walkPlayers P st ↔ x ∈ walkPlayers Q st)
    (f : Fact) (hx : f.2.head? = some x) :
    f ∈ walk ik cur ms P passed ↔ f ∈ walk ik cur ms Q passed := by
  rw [walk_mem ik cur passed x ms P f hx, walk_mem ik cur passed x ms Q f hx]
  apply exists_congr
  intro m
  apply and_congr_right
  intro hm
  rw [members m hm, walkFold_congr (events m hm)]

/-- Keep the event inside the existential. Two different events naming the
same subject cannot supply different parts of a single guard check. -/
def Triggered (P : List Fact) (x : String) (st : Step) : Prop :=
  ∃ e ∈ P, e.1 = st.k ∧ e.2[st.pos - 1]? = some x ∧ Guard.permits P st.tr e = true

theorem walkPlayers_iff (P : List Fact) (x : String) (st : Step) :
    x ∈ walkPlayers P st ↔ Triggered P x st := by
  rw [walkPlayers, List.mem_filterMap, Triggered]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  simp only [Bool.and_eq_true, beq_iff_eq]
  split
  · rename_i h
    simp [h.1, h.2]
  · rename_i h
    exact iff_of_false (by simp) fun ⟨hk, _, hp⟩ => h ⟨hk, hp⟩

private def advance (P : List Fact) (x : String) (st : Step) (r : String × List String) :=
  if r.1 == st.src && (walkPlayers P st).contains x then (st.dst, st.tr :: r.2) else r

private theorem fold_cons (P : List Fact) (x : String) (st : Step) (steps : List Step) (r : String × List String) :
    walkFold P x (st :: steps) r = walkFold P x steps (advance P x st r) := by
  cases r
  rfl

private theorem advance_passed (P : List Fact) (x tr : String) (st : Step) (r : String × List String) :
    tr ∈ (advance P x st r).2 ↔ tr ∈ r.2 ∨ st.tr = tr ∧ r.1 = st.src ∧ Triggered P x st := by
  unfold advance
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, walkPlayers_iff] at h
  · simp only [List.mem_cons, h, and_true]
    rw [or_comm, eq_comm]
  · rw [iff_false_intro h, and_false, or_false]

/-- A step can be taken precisely where its preceding steps leave the
subject at its source and a single permitted event names that subject. -/
def PassedAt (P : List Fact) (x tr : String) (steps : List Step) (start : String × List String) : Prop :=
  ∃ pre st post, steps = pre ++ st :: post ∧ st.tr = tr ∧
    (walkFold P x pre start).1 = st.src ∧ Triggered P x st

private theorem fold_passed (P : List Fact) (x tr : String) (steps : List Step) (start : String × List String) :
    tr ∈ (walkFold P x steps start).2 ↔ tr ∈ start.2 ∨ PassedAt P x tr steps start := by
  induction steps generalizing start with
  | nil => simp [walkFold, PassedAt]
  | cons st steps ih =>
    rw [fold_cons, ih, advance_passed]
    constructor
    · rintro ((h | ⟨ht, hs, hp⟩) | ⟨pre, t, post, he, ht, hs, hp⟩)
      · exact .inl h
      · exact .inr ⟨[], st, steps, rfl, ht, hs, hp⟩
      · exact .inr ⟨st :: pre, t, post, by rw [he]; rfl, ht, by rw [fold_cons]; exact hs, hp⟩
    · rintro (h | ⟨pre, t, post, he, ht, hs, hp⟩)
      · exact .inl (.inl h)
      cases pre with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact .inl (.inr ⟨ht, hs, hp⟩)
      | cons a pre =>
        obtain ⟨rfl, tail⟩ := List.cons.inj he
        rw [fold_cons] at hs
        exact .inr ⟨pre, t, post, tail, ht, hs, hp⟩

/-- With distinct status and passage tags and recording enabled, every
passage has a guarded cause at the source, and every such passage is recorded. -/
theorem walk_passed_iff {ik cur passed x tr : String} {ms : List Machine} {P : List Fact}
    (tags : passed ≠ cur) (recording : passed.isEmpty = false) :
    (passed, [x, tr]) ∈ walk ik cur ms P passed ↔
      ∃ m ∈ ms, x ∈ walkMembers ik P m ∧ PassedAt P x tr m.steps (m.start, []) := by
  rw [walk_mem ik cur passed x ms P (passed, [x, tr]) rfl]
  simp [walkRows_mem, tags, recording, fold_passed]

private theorem moved_iff (P : List Fact) (x : String) (m : Machine) :
    (walkFold P x m.steps (m.start, [])).2 ≠ [] ↔ ∃ tr, PassedAt P x tr m.steps (m.start, []) := by
  constructor
  · intro h
    obtain ⟨tr, ht⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨tr, by simpa [fold_passed] using ht⟩
  · rintro ⟨tr, ht⟩ he
    have h := (fold_passed P x tr m.steps (m.start, [])).mpr (.inr ht)
    simp [he] at h

/-- Recording a passage makes the fold responsible for the resulting
Status. Until then the ordinary rules are responsible for the seed.
Without a passage relation the fold supplies the initial Status too. -/
theorem walk_current_iff {ik cur passed x s : String} {ms : List Machine} {P : List Fact}
    (tags : passed ≠ cur) :
    (cur, [x, s]) ∈ walk ik cur ms P passed ↔
      ∃ m ∈ ms, x ∈ walkMembers ik P m ∧
        (passed.isEmpty = true ∨ ∃ tr, PassedAt P x tr m.steps (m.start, [])) ∧
        s = (walkFold P x m.steps (m.start, [])).1 := by
  rw [walk_mem ik cur passed x ms P (cur, [x, s]) rfl]
  simp [walkRows_mem, Ne.symm tags, moved_iff]

/-- Permuting the population, including guard attachments, references
and witnesses, preserves membership of the subject's output facts.
The machine's declared step order is fixed. -/
theorem walk_subject_perm {ik cur passed x : String} {ms : List Machine} {P Q : List Fact}
    (perm : P.Perm Q) (f : Fact) (hx : f.2.head? = some x) :
    f ∈ walk ik cur ms P passed ↔ f ∈ walk ik cur ms Q passed := by
  apply walk_subject (x := x) _ _ f hx
  · intro m _
    exact (perm.filterMap _).mem_iff
  · intro m _ st _
    simp only [walkPlayers_iff, Triggered, perm.mem_iff, Guard.permits_perm perm]

structure GuardedWalk : Prop where
  player : ∀ P x st, x ∈ walkPlayers P st ↔ Triggered P x st
  current : ∀ {ik cur passed x s : String} {ms : List Machine} {P : List Fact},
    passed ≠ cur → ((cur, [x, s]) ∈ walk ik cur ms P passed ↔
      ∃ m ∈ ms, x ∈ walkMembers ik P m ∧
        (passed.isEmpty = true ∨ ∃ tr, PassedAt P x tr m.steps (m.start, [])) ∧
        s = (walkFold P x m.steps (m.start, [])).1)
  passed : ∀ {ik cur passed x tr : String} {ms : List Machine} {P : List Fact},
    passed ≠ cur → passed.isEmpty = false →
      ((passed, [x, tr]) ∈ walk ik cur ms P passed ↔
        ∃ m ∈ ms, x ∈ walkMembers ik P m ∧ PassedAt P x tr m.steps (m.start, []))
  perm : ∀ {ik cur passed x : String} {ms : List Machine} {P Q : List Fact},
    P.Perm Q → ∀ f : Fact, f.2.head? = some x →
      (f ∈ walk ik cur ms P passed ↔ f ∈ walk ik cur ms Q passed)

theorem guardedWalk : GuardedWalk where
  player := walkPlayers_iff
  current := walk_current_iff
  passed := walk_passed_iff
  perm := walk_subject_perm

end Core.Serve
