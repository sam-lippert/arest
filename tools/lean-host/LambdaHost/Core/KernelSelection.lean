import LambdaHost.Core.KernelProjection
import LambdaHost.Core.KernelBasis

/-!
Recover all seed rows directly from a population with a single FP program.
Compute ownership once per population. A conflicting row can refer to an
owned identifier from either direction, so test both roles before deciding
to discard it. Selection preserves the input order and all repetitions.
-/
namespace Core.KernelSelection
open Mu Algebra KernelProjection KernelSeed
open Bootstrap (vocabulary)

/-- Supply each fact with the discovered role, reading and key identifiers. -/
def bindings : Form := listF [membersF hasRole vocabulary, membersF hasReading vocabulary,
  keysF vocabulary]

private def env (rs rd cs : List String) : Obj := .q [row rs, row rd, row cs]
private def tagged (rs rd cs : List String) (f : Fact) : Obj := .q [f.obj, env rs rd cs]

theorem bound (p : List Fact) : evF bindings (popObj p) =
    some (env (members p hasRole) (members p hasReading) (keys p)) := by
  simp only [bindings, evF_listF, List.mapM_cons, List.mapM_nil, members_valid, keys_valid]
  rfl

private def named (r : String) : Form :=
  .comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.const (.a r)))

private def cells : Form := .comp (.prim "tl") (.sel 1)
private def roots : Form := hasF 0 cells (.const (row vocabulary))
private def uses (k i : Nat) : Form := hasF k cells (.comp (.sel i) (.sel 2))
private def either (p q : Form) : Form := .cond p (.const T) q

/-- Every test, including the guard before selecting a position, runs
inside the program. Unrelated rows need no assumed arity. -/
def keep : Form :=
  .cond (named hasRole) (either roots (uses 1 1)) <|
  .cond (named hasReading) (either roots (uses 1 2)) <|
  .cond (named playedBy) (uses 1 1) <|
  .cond (named isPrimary) (uses 0 2) <|
  .cond (named atPos) (either (uses 0 1) (uses 2 2)) <|
  .cond (either (either (named spans) (named classified)) (named modality))
    (uses 0 3) (.const F)

private theorem branch {input : Obj} {p y n : Form} {b t e : Bool}
    (hp : evF p input = some (tv b)) (hy : evF y input = some (tv t))
    (hn : evF n input = some (tv e)) :
    evF (.cond p y n) input = some (tv (if b then t else e)) := by
  rw [Compare.evF_cond_tv hp, hy, hn]
  split <;> rfl

private theorem union {input : Obj} {p q : Form} {a b : Bool}
    (hp : evF p input = some (tv a)) (hq : evF q input = some (tv b)) :
    evF (either p q) input = some (tv (a || b)) := by
  rw [either, Compare.evF_cond_tv hp, hq]
  cases a <;> rfl

theorem test (rs rd cs : List String) (f : Fact) :
    evF keep (tagged rs rd cs f) = some (tv (relevant rs.contains rd.contains cs.contains f)) := by
  let input := tagged rs rd cs f
  have name (r : String) : evF (named r) input = some (tv (f.1 == r)) := by
    change prim "eq" (.q [.a f.1,.a r]) = _
    rw [prim_eq]
    rfl
  have hc : evF cells input = some (row f.2) := by
    change prim "tl" f.obj = _
    exact prim_tl _ _
  have root : evF roots input = some (tv (f.2[0]?.any vocabulary.contains)) :=
    hasF_correct 0 hc (evF_const _ _)
  have role (k : Nat) : evF (uses k 1) input = some (tv (f.2[k]?.any rs.contains)) :=
    hasF_correct k hc rfl
  have reading (k : Nat) : evF (uses k 2) input = some (tv (f.2[k]?.any rd.contains)) :=
    hasF_correct k hc rfl
  have key : evF (uses 0 3) input = some (tv (f.2[0]?.any cs.contains)) :=
    hasF_correct 0 hc rfl
  exact branch (name hasRole) (union root (role 1)) <|
    branch (name hasReading) (union root (reading 1)) <|
    branch (name playedBy) (role 1) <|
    branch (name isPrimary) (reading 0) <|
    branch (name atPos) (union (role 0) (reading 2)) <|
    branch (union (union (name spans) (name classified)) (name modality)) key (evF_const F _)

def program : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter keep)
    (.comp (.prim "distr") (.pair (.prim "id") bindings)))

private theorem filtered (rs rd cs : List String) (p : List Fact) :
    evF (.filter keep) (.q (p.map (tagged rs rd cs))) =
      some (.q ((p.filter (relevant rs.contains rd.contains cs.contains)).map (tagged rs rd cs))) := by
  rw [evF_filter _ _ (by
    intro x hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    rw [test]
    rfl), List.filter_map]
  have eq : (fun x => holds (evF keep x)) ∘ tagged rs rd cs =
      relevant rs.contains rd.contains cs.contains := by
    funext f
    rw [Function.comp_apply, test, holds_tv]
  rw [eq]

theorem selected (p : List Fact) : evF program (popObj p) = some (popObj (slice p)) := by
  rw [program, evF_comp, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some,
      bound, Option.bind_some, Option.bind_some, evF_prim, popObj, prim_distr, Option.bind_some,
      List.map_map]
  let rs := members p hasRole
  let rd := members p hasReading
  let cs := keys p
  change (evF (.filter keep) (.q (p.map (tagged rs rd cs)))).bind _ = _
  rw [filtered, Option.bind_some, evF_alpha]
  change (((slice p).map (tagged rs rd cs)).mapM (evF (.sel 1))).map Obj.q = _
  rw [List.mapM_map, mapM_some (evF (.sel 1) ∘ tagged rs rd cs) Fact.obj _ (fun _ _ => rfl)]
  rfl

/-- Executable reader. The only argument is the raw population. -/
def read (p : List Fact) : Option (List Fact) :=
  (evF program (popObj p)).bind Obj.pop?

theorem read_eq (p : List Fact) : read p = some (slice p) := by
  rw [read, selected, Option.bind_some, pop_obj]

/-- read, the rows taken as they are found (read_eq). -/
def readFast (p : List Fact) : Option (List Fact) := some (slice p)
@[csimp] theorem read_eq_readFast : @read = @readFast := by funext p; exact read_eq p

theorem executes (reg : Reg) (p : List Fact) :
    Den KernelBasis.table reg program.toV (popObj p).toV = some (popObj (slice p)).toV :=
  KernelBasis.bridge reg _ (by decide) _ _ (selected p)

theorem fuel (p : List Fact) : ∃ n, ∀ m ≥ n, ∀ reg : Reg,
    den KernelBasis.table reg m program.toV (popObj p).toV = some (popObj (slice p)).toV := by
  obtain ⟨n,hn⟩ := (Den_eq_some _ _).mp (executes (fun _ => none) p)
  exact ⟨n,fun _ hm reg => den_le _ reg hm (toOption_eq_some.mpr
    (ev_reg _ reg n _ _ _ (toOption_eq_some.mp hn)))⟩

structure Correct : Prop where
  projection : KernelProjection.Correct
  extraction : ∀ p, read p = some (slice p)
  sufficient : ∀ p, ∃ n, ∀ m ≥ n, ∀ reg : Reg,
    den KernelBasis.table reg m program.toV (popObj p).toV = some (popObj (slice p)).toV

theorem correct : Correct := ⟨KernelProjection.correct, read_eq, fuel⟩

end Core.KernelSelection
