import LambdaHost.Core.SignedScope
import LambdaHost.Core.CellBounds

/-! Cost the extra role probes before pricing SQLite or any other
registration. A stage sees only replies from earlier stages. -/

namespace Core.MachineReads
open Serve.CellRead

/-- The actual source of players at the beginning of one stage. -/
def sourceF (A : Serve.App) : Source → Form
  | .subject => .sel 2
  | .steps => .comp (possibleF A) (.sel 3)
  | .role k i => .comp (.comp (.alpha (.sel (i+1))) (typeF k)) (.sel 3)

def requestF (A : Serve.App) (xs : Layer) : Form :=
  .comp (.prim "dedup") (catF (xs.map fun e =>
    Form.comp (.prim "distl") (.pair (.const (roleObj (e.ft, e.position))) (sourceF A e.source))))

theorem emitted (A : Serve.App) (xs : Layer) :
    layerF A xs = listF [.sel 1, .sel 2, .comp (.prim "dedup") (catF [.sel 3,
      .comp (.prim "app:roles") (.pair (.sel 1) (requestF A xs))])] := by
  have body : (fun e : Probe =>
      let ids := match e.source with
        | .subject => Form.sel 2
        | .steps => Form.comp (possibleF A) (.sel 3)
        | .role k i => Form.comp (.comp (.alpha (.sel (i+1))) (typeF k)) (.sel 3)
      Form.comp (.prim "distl") (.pair (.const (.q [.a e.ft, .n e.position])) ids)) =
      (fun e => Form.comp (.prim "distl") (.pair (.const (roleObj (e.ft, e.position))) (sourceF A e.source))) := by
    funext e
    cases e with
    | mk ft i src => cases src <;> rfl
  unfold requestF
  rw [← body]
  rfl

def batch (values : Source → List Obj) (xs : Layer) :=
  xs.flatMap fun e => (values e.source).map fun x => Obj.q [roleObj (e.ft,e.position), x]

private theorem pairs (A : Serve.App) (xs : Layer) (v : Source → List Obj) (z : Obj)
    (h : ∀ e ∈ xs, evF (sourceF A e.source) z = some (.q (v e.source))) :
    evF (catF (xs.map fun e =>
      Form.comp (.prim "distl") (.pair (.const (roleObj (e.ft, e.position))) (sourceF A e.source)))) z =
      some (.q (batch v xs)) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have tail := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [List.map_cons, catF, evF_comp, evF_pair, evF_comp, evF_pair, evF_const,
      Option.bind_some, h e (by simp), Option.bind_some, Option.bind_some, evF_prim, prim_distl,
      Option.bind_some, tail, Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [batch]

/-- No demand for a whole relation is hidden in a layer. Deduplication
can only lower the number of role and player pairs sent to the effect. -/
theorem layerBound (A : Serve.App) (xs : Layer) (v : Source → List Obj) (z : Obj) (limit : Nat)
    (h : ∀ e ∈ xs, evF (sourceF A e.source) z = some (.q (v e.source)))
    (cap : ∀ e ∈ xs, (v e.source).length ≤ limit) :
    evF (requestF A xs) z = some (.q (dedupL (batch v xs))) ∧
    (dedupL (batch v xs)).length ≤ xs.length * limit := by
  constructor
  · rw [requestF, evF_comp, pairs A xs v z h, Option.bind_some, evF_prim, prim_dedup]
  · refine Nat.le_trans (dedupL_length_le _) ?_
    clear h
    induction xs with
    | nil => simp [batch]
    | cons e es ih =>
      have ht := ih fun d hd => cap d (List.mem_cons_of_mem _ hd)
      have he := cap e (by simp)
      simp only [batch, List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.succ_mul] at ht ⊢
      omega

structure Correct : Prop where
  program : ∀ A xs, layerF A xs = listF [.sel 1, .sel 2, .comp (.prim "dedup") (catF [.sel 3,
    .comp (.prim "app:roles") (.pair (.sel 1) (requestF A xs))])]
  calls : ∀ A (xs : Layer) (v : Source → List Obj) z limit,
    (∀ e ∈ xs, evF (sourceF A e.source) z = some (.q (v e.source))) →
    (∀ e ∈ xs, (v e.source).length ≤ limit) →
    evF (requestF A xs) z = some (.q (dedupL (batch v xs))) ∧
    (dedupL (batch v xs)).length ≤ xs.length * limit

theorem correct : Correct := ⟨emitted, layerBound⟩

end Core.MachineReads
