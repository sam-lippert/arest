import LambdaHost.Core.GridArrangement

/-!
Typed measurement evidence for the desired and final passes of
`kernel.measure`. A query carries the child identity and both constraints.
The size supplied by the device is an observation, measured in whole
nonnegative logical units. The host retains the active request batch.
-/
namespace Core.GridProtocol
open GridArrangement

abbrev Query := String × Request
abbrev Answer := Query × Size

def identityOf (a : Answer) := a.1.1

/-- A reply is a bijection on the complete requests. A second answer
for the same child is invalid even if it cites different constraints. -/
def evidence (qs : List Query) (rs : List Answer) : Prop :=
  (rs.map identityOf).Nodup ∧ (rs.map Prod.fst).Perm qs

instance (qs : List Query) (rs : List Answer) : Decidable (evidence qs rs) := by
  unfold evidence
  infer_instance

/-- An unasked measurement is never consumed by an accepted arrangement. -/
def observed (rs : List Answer) : Measure :=
  fun k q => (rs.lookup (k, q)).getD ⟨0, 0⟩

def reply (qs : List Query) (rs : List Answer) : Option Measure :=
  if evidence qs rs then some (observed rs) else none

def questions (g : Grid) (cs : List Child) : List Query :=
  (cs.filter (fun c => decide (c.visibility ≠ .collapsed))).map (fun c => (c.key, request g c))

def answer (qs : List Query) (m : Measure) : List Answer :=
  qs.map fun q => (q, m q.1 q.2)

/-- The final track allocation can differ from the grid which issued the
questions. Validate the batch against that original grid before placement. -/
def finish (g h : Grid) (cs : List Child) (rs : List Answer) : Option (List Frame) :=
  if (cs.map Child.key).Nodup then
    (reply (questions g cs) rs).bind fun m => arrange g h m cs
  else none

private theorem lookup_hit {rs : List Answer} {q : Query} {z : Size}
    (unique : (rs.map identityOf).Nodup) (hit : (q,z) ∈ rs) :
    rs.lookup q = some z := by
  induction rs with
  | nil => simp at hit
  | cons a rs ih =>
    obtain ⟨p,w⟩ := a
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hit with eq | tail
    · cases eq
      simp
    · have ne : q ≠ p := by
        intro eq
        subst p
        exact unique.1 (List.mem_map.mpr ⟨_, tail, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, ih unique.2 tail]

private theorem reordered {rs ts : List Answer} (p : rs.Perm ts)
    (unique : (ts.map identityOf).Nodup) : observed rs = observed ts := by
  funext k q
  unfold observed
  cases e : rs.lookup (k,q) with
  | none =>
    have missing := List.lookup_eq_none_iff.mp e
    rw [List.lookup_eq_none_iff.mpr (fun a ha => missing a (p.mem_iff.mpr ha))]
  | some z =>
    obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp e
    have hit : ((k,q),z) ∈ rs := by rw [eq]; simp
    rw [lookup_hit unique (p.mem_iff.mp hit)]

theorem reply_perm (qs : List Query) {rs ts : List Answer} (p : rs.Perm ts) :
    reply qs rs = reply qs ts := by
  have same : evidence qs rs ↔ evidence qs ts :=
    and_congr (p.map identityOf).nodup_iff
      ⟨fun h => (p.map Prod.fst).symm.trans h, fun h => (p.map Prod.fst).trans h⟩
  by_cases ok : evidence qs ts
  · rw [reply, reply, ite_eq_left (same.mpr ok), ite_eq_left ok, reordered p ok.1]
  · rw [reply, reply, ite_eq_right (mt same.mp ok), ite_eq_right ok]

theorem issued (g : Grid) (cs : List Child) (q : Query) :
    q ∈ questions g cs ↔ ∃ c ∈ cs, c.visibility ≠ .collapsed ∧ (c.key, request g c) = q := by
  simp [questions, and_assoc]

private theorem faithful (g : Grid) (cs : List Child) (m : Measure)
    (unique : (cs.map Child.key).Nodup) :
    evidence (questions g cs) (answer (questions g cs) m) := by
  refine ⟨?_, ?_⟩
  · simp only [answer, questions, List.map_map, Function.comp_def, identityOf]
    exact unique.sublist (List.filter_sublist.map Child.key)
  · simp [answer, Function.comp_def]

/-- The callback loop in layout.js can return its answers in any order.
With unique child identities it implements exactly the same arrangement
as supplying the measurement function directly, even on invalid spans. -/
theorem callback (g h : Grid) (cs : List Child) (m : Measure) (rs : List Answer)
    (keys : (cs.map Child.key).Nodup) (p : rs.Perm (answer (questions g cs) m)) :
    finish g h cs rs = arrange g h m cs := by
  have ok := faithful g cs m keys
  rw [finish, ite_eq_left keys, reply_perm _ p, reply, ite_eq_left ok, Option.bind_some]
  unfold arrange
  split
  · apply congrArg some
    apply List.map_congr_left
    intro c hc
    by_cases hidden : c.visibility = .collapsed
    · simp [frame, GridArrangement.measure, hidden]
    · have inQs := (issued g cs (c.key, request g c)).mpr ⟨c, hc, hidden, rfl⟩
      have hit : ((c.key, request g c), m c.key (request g c)) ∈ answer (questions g cs) m :=
        List.mem_map.mpr ⟨_, inQs, rfl⟩
      simp [frame, GridArrangement.measure, hidden, observed, lookup_hit ok.1 hit]
  · rfl

theorem checked {g h : Grid} {cs : List Child} {rs : List Answer} {fs : List Frame} :
    finish g h cs rs = some fs ↔ (cs.map Child.key).Nodup ∧
      evidence (questions g cs) rs ∧ arrange g h (observed rs) cs = some fs := by
  by_cases keys : (cs.map Child.key).Nodup <;> by_cases ok : evidence (questions g cs) rs <;>
    simp [finish, keys, reply, ok]

theorem used {g h : Grid} {cs : List Child} {rs : List Answer} {fs : List Frame}
    (ok : finish g h cs rs = some fs) (c : Child) (hc : c ∈ cs) (live : c.visibility ≠ .collapsed) :
    ∃ z, ((c.key, request g c), z) ∈ rs ∧ place h c z ∈ fs ∧ contained h c (place h c z).box := by
  obtain ⟨_, ⟨unique, perm⟩, arr⟩ := checked.mp ok
  have q := (issued g cs (c.key, request g c)).mpr ⟨c, hc, live, rfl⟩
  obtain ⟨⟨k,z⟩, hit, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr q)
  change k = (c.key, request g c) at eq
  subst k
  refine ⟨z, hit, ?_⟩
  have placed := GridArrangement.correct.withinSpans _ _ _ _ _ arr c hc
  simpa [frame, GridArrangement.measure, live, observed, lookup_hit unique hit] using placed

structure Correct : Prop where
  tracks : GridTracks.Correct
  arrangement : GridArrangement.Correct
  asked : ∀ g cs q, q ∈ questions g cs ↔
    ∃ c ∈ cs, c.visibility ≠ .collapsed ∧ (c.key, request g c) = q
  exactBatch : ∀ qs rs, (reply qs rs).isSome = true ↔
    (rs.map identityOf).Nodup ∧ (rs.map Prod.fst).Perm qs
  independent : ∀ qs (rs ts : List Answer), rs.Perm ts → reply qs rs = reply qs ts
  admission : ∀ g h cs rs fs, finish g h cs rs = some fs ↔
    (cs.map Child.key).Nodup ∧ evidence (questions g cs) rs ∧ arrange g h (observed rs) cs = some fs
  measured : ∀ g h cs rs fs, finish g h cs rs = some fs →
    ∀ c ∈ cs, c.visibility ≠ .collapsed →
    ∃ z, ((c.key, request g c), z) ∈ rs ∧ place h c z ∈ fs ∧ contained h c (place h c z).box
  placed : ∀ g h cs m (rs : List Answer), (cs.map Child.key).Nodup →
    rs.Perm (answer (questions g cs) m) → finish g h cs rs = arrange g h m cs
  sameFrames : ∀ g h cs (rs ts : List Answer), rs.Perm ts → finish g h cs rs = finish g h cs ts

theorem correct : Correct := by
  refine ⟨GridTracks.correct, GridArrangement.correct, issued, ?_, fun _ _ _ => reply_perm _,
    fun _ _ _ _ _ => checked, fun _ _ _ _ _ => used, callback, ?_⟩
  · intro qs rs
    change (reply qs rs).isSome = true ↔ evidence qs rs
    by_cases ok : evidence qs rs <;> simp [reply, ok]
  · intro g h cs rs ts p
    rw [finish, finish, reply_perm _ p]

private def label : Query := ("heading", ⟨81, none⟩)
private def hidden : Query := ("editor", ⟨30, some 40⟩)
private def results : List Answer := [(hidden, ⟨15,18⟩), (label, ⟨60,28⟩)]
#guard (reply [label,hidden] results).isSome
#guard (reply [label,hidden] results.reverse).isSome
#guard (reply [label,hidden] results.tail).isNone
#guard (reply [label,hidden] (results ++ results)).isNone
#guard (reply [("heading", ⟨81, some 57⟩), hidden] results).isNone
#guard (reply [label,label] [(label, ⟨60,28⟩), (label, ⟨61,20⟩)]).isNone

end Core.GridProtocol
