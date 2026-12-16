import LambdaHost.OpenWorld
import LambdaHost.Core.JoinCore
/-
DEFINITION 3 OVER THE APP'S FACTS, AND THE DENIED LEG AS THE CLOSED WORLD'S "NOT". LambdaHost.OpenWorld states the
paper's Definition 3 of any ground facts: a fact is true if stored, false if explicitly negated, and unknown otherwise,
unknown collapsing to false under the closed world. Read over the core's facts, each a fact type and its values, a
Schema says how each fact is read (the world of its type: closed, open over the stored population, or open over an
external system whose documents are read entity by entity), and Knowledge is what the store holds: its population, the
explicit negations, the entities whose documents were read and the facts read from them.

The core reads a denied leg as a minus (Join.step): it keeps an assignment where no fact of the leg's type matches it,
so it reads a fact's absence as its falsity. Over a fact type read under the closed world that is exactly Definition
3's "not": a denied leg keeps an assignment exactly where every fact of its type the assignment matches is known false
(step_denied_closed). A said leg joins stored facts alone, each known true (step_said_known). Over an open-world fact
type absence is unknown, and reading it as false is the misreading LambdaHost.OpenWorld exhibits
(closed_world_misreading_unsound): so each leg of a rule whose denied legs are over closed-world fact types reads its
facts as Definition 3 does.
-/
namespace Core.World

/-- A said leg joins stored facts alone, and Definition 3 holds each true. -/
theorem step_said_known (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String)
    {P : List Fact} (hP : K.P = P) {l : Join.Leg} (hl : l.neg = false) {envs : List Join.Env} {e' : Join.Env}
    (h : e' ∈ Join.step P envs l) :
    ∃ e ∈ envs, ∃ v, Join.matchArgs e l.args v = some e' ∧ OpenWorld.val3 S K (l.ft, v) = some true := by
  obtain ⟨e, he, v, hv, hm⟩ := (Join.mem_step_pos hl).mp h
  refine ⟨e, he, v, hm, ?_⟩
  have : (l.ft, v) ∈ K.P := hP ▸ mem_ofType.mp hv
  simp [OpenWorld.val3, this]

/-- A denied leg over a fact type read under the closed world keeps an assignment exactly where every fact of that
type the assignment matches is known false by Definition 3: the anti-join is the closed world's "not". -/
theorem step_denied_closed (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String)
    {P : List Fact} (hP : K.P = P) {l : Join.Leg} (hl : l.neg = true) (hc : ∀ v, S.kind (l.ft, v) = .cwa)
    (envs : List Join.Env) (e : Join.Env) :
    e ∈ Join.step P envs l ↔ e ∈ envs ∧ ∀ v, (Join.matchArgs e l.args v).isSome →
      OpenWorld.eval3 S K (.not (.atom (l.ft, v))) = some true := by
  have hn : ∀ v, OpenWorld.eval3 S K (.not (.atom (l.ft, v))) = some true ↔ (l.ft, v) ∉ P := by
    intro v
    rw [OpenWorld.anti_join_closed S K _ (hc v), hP]
    simp
  simp only [Join.step, hl, ite_true, List.mem_filter, List.all_eq_true, hn]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun v hs hm => ?_⟩
    have := h v (mem_ofType.mpr hm)
    simp_all
  · rintro ⟨he, h⟩
    refine ⟨he, fun v hv => ?_⟩
    have hm := mem_ofType.mp hv
    cases hmv : Join.matchArgs e l.args v with
    | none => rfl
    | some _ => exact absurd hm (h v (by simp [hmv]))

end Core.World
