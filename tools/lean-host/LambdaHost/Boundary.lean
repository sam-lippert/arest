/-
The paper's Corollary 7 (Enumerable host boundary): the definitions a host supplies, the registered ones, are where
unverified partial computation may enter, and nowhere else.

DEFS is a list of named definitions, each compiled (a body in a total expression language, calling only definitions of
lower rank: Definition 10's admitted compiled definition, its call graph acyclic) or registered (host code, any partial
function). Evaluation is by fuel, as every host's mu is. Proved: an expression whose calls reach only compiled
definitions evaluates within a fuel computed from it, so it is total; and the boundary, the registered definitions,
is a filter over DEFS, so an evaluation that fails at every fuel has called a definition that is not compiled.
-/
namespace Boundary

/-- The expressions a compiled definition's body is made of: a constant, its argument, a total base operation, and a
call of a named definition. -/
inductive Expr where
  | const (n : Nat)
  | arg
  | add (a b : Expr)
  | call (f : String) (a : Expr)

/-- A definition: compiled, with a body and a rank its body's calls must lie below; or registered, host code. -/
inductive Def where
  | compiled (rank : Nat) (body : Expr)
  | registered (impl : Nat → Option Nat)

abbrev Defs := List (String × Def)

def find : Defs → String → Option Def
  | [], _ => none
  | (g, d) :: rest, f => if g = f then some d else find rest f

/-- One level of evaluation: a call of a compiled definition goes to k, the evaluation of its body; a registered one
answers what its host code answers, which may be nothing. -/
def evalE (D : Defs) (k : Expr → Nat → Option Nat) : Expr → Nat → Option Nat
  | .const n, _ => some n
  | .arg, x => some x
  | .add a b, x => (evalE D k a x).bind fun u => (evalE D k b x).bind fun v => some (u + v)
  | .call f a, x => (evalE D k a x).bind fun v =>
    match find D f with
    | some (.compiled _ body) => k body v
    | some (.registered impl) => impl v
    | none => none

/-- Evaluation within fuel: each level of compiled calls spends one. -/
def eval (D : Defs) : Nat → Expr → Nat → Option Nat
  | 0 => evalE D fun _ _ => none
  | n + 1 => evalE D (eval D n)

/-- The definitions an expression calls. -/
def calls : Expr → List String
  | .const _ | .arg => []
  | .add a b => calls a ++ calls b
  | .call f a => f :: calls a

/-- An expression's calls all reach compiled definitions of rank below r. -/
def Below (D : Defs) (r : Nat) (e : Expr) : Prop :=
  ∀ f ∈ calls e, ∃ k body, find D f = some (.compiled k body) ∧ k < r

/-- DEFS is admitted: every compiled definition's body calls only compiled definitions of lower rank. -/
def Admitted (D : Defs) : Prop :=
  ∀ f k body, find D f = some (.compiled k body) → Below D k body

/-- The host boundary: the registered definitions, a filter over DEFS. -/
def boundary (D : Defs) : List String :=
  (D.filter fun d => match d.2 with | .registered _ => true | _ => false).map (·.1)

theorem evalE_mono (D : Defs) (k k' : Expr → Nat → Option Nat)
    (hk : ∀ b v w, k b v = some w → k' b v = some w) :
    ∀ e x w, evalE D k e x = some w → evalE D k' e x = some w := by
  intro e
  induction e with
  | const n => intro x w h; exact h
  | arg => intro x w h; exact h
  | add a b iha ihb =>
    intro x w h
    simp only [evalE, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, v, hv, hw⟩ := h
    exact ⟨u, iha x u hu, v, ihb x v hv, hw⟩
  | call f a iha =>
    intro x w h
    simp only [evalE, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, hm⟩ := h
    refine ⟨u, iha x u hu, ?_⟩
    cases hf : find D f with
    | none => simp [hf] at hm
    | some d =>
      cases d with
      | compiled r body => simp only [hf] at hm ⊢; exact hk body u w hm
      | registered impl => simp only [hf] at hm ⊢; exact hm

/-- More fuel answers what less fuel answered. -/
theorem eval_mono (D : Defs) : ∀ n e x w, eval D n e x = some w → eval D (n + 1) e x = some w := by
  intro n
  induction n with
  | zero => exact evalE_mono D _ _ (fun _ _ _ h => by simp at h)
  | succ n ih => exact evalE_mono D _ _ ih

theorem eval_mono_le (D : Defs) (n n' : Nat) (hle : n ≤ n') (e : Expr) (x w : Nat)
    (h : eval D n e x = some w) : eval D n' e x = some w := by
  induction hle with
  | refl => exact h
  | step _ ih => exact eval_mono D _ e x w ih

/-- Corollary 7, totality: in an admitted DEFS, an expression whose calls reach only compiled definitions of rank
below r evaluates within fuel r, for every argument. -/
theorem compiled_total (D : Defs) (hD : Admitted D) :
    ∀ r e, Below D r e → ∀ x, ∃ v, eval D r e x = some v := by
  intro r
  induction r with
  | zero =>
    intro e he x
    induction e generalizing x with
    | const n => exact ⟨n, rfl⟩
    | arg => exact ⟨x, rfl⟩
    | add a b iha ihb =>
      obtain ⟨u, hu⟩ := iha (fun f hf => he f (by simp [calls, hf])) x
      obtain ⟨w, hw⟩ := ihb (fun f hf => he f (by simp [calls, hf])) x
      exact ⟨u + w, by simp only [eval] at hu hw ⊢; simp [evalE, hu, hw]⟩
    | call f a _ =>
      obtain ⟨k, body, _, hk⟩ := he f (by simp [calls])
      omega
  | succ r ihr =>
    intro e he x
    induction e generalizing x with
    | const n => exact ⟨n, rfl⟩
    | arg => exact ⟨x, rfl⟩
    | add a b iha ihb =>
      obtain ⟨u, hu⟩ := iha (fun f hf => he f (by simp [calls, hf])) x
      obtain ⟨w, hw⟩ := ihb (fun f hf => he f (by simp [calls, hf])) x
      exact ⟨u + w, by simp only [eval] at hu hw ⊢; simp [evalE, hu, hw]⟩
    | call f a iha =>
      obtain ⟨u, hu⟩ := iha (fun g hg => he g (by simp [calls, hg])) x
      obtain ⟨k, body, hf, hk⟩ := he f (by simp [calls])
      -- the body calls below k ≤ r, so fuel r evaluates it
      have hb : Below D r body := fun g hg => by
        obtain ⟨k', b', hg', hk'⟩ := hD f k body hf g hg
        exact ⟨k', b', hg', by omega⟩
      obtain ⟨v, hv⟩ := ihr body hb u
      refine ⟨v, ?_⟩
      simp only [eval] at hu ⊢
      simp [evalE, hu, hf, hv]

/-- An expression's calls are all compiled: then some rank lies above them all. -/
theorem below_some (D : Defs) (e : Expr) (h : ∀ f ∈ calls e, ∃ k body, find D f = some (.compiled k body)) :
    ∃ r, Below D r e := by
  induction e with
  | const n => exact ⟨0, fun f hf => by simp [calls] at hf⟩
  | arg => exact ⟨0, fun f hf => by simp [calls] at hf⟩
  | add a b iha ihb =>
    obtain ⟨ra, ha⟩ := iha (fun f hf => h f (by simp [calls, hf]))
    obtain ⟨rb, hb⟩ := ihb (fun f hf => h f (by simp [calls, hf]))
    refine ⟨max ra rb, fun f hf => ?_⟩
    simp only [calls, List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨k, body, e, hk⟩ := ha f hf; exact ⟨k, body, e, by omega⟩
    · obtain ⟨k, body, e, hk⟩ := hb f hf; exact ⟨k, body, e, by omega⟩
  | call g a iha =>
    obtain ⟨ra, ha⟩ := iha (fun f hf => h f (by simp [calls, hf]))
    obtain ⟨kg, bg, hg⟩ := h g (by simp [calls])
    refine ⟨max ra (kg + 1), fun f hf => ?_⟩
    simp only [calls, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨kg, bg, hg, by omega⟩
    · obtain ⟨k, body, e, hk⟩ := ha f hf; exact ⟨k, body, e, by omega⟩

/-- Corollary 7, the boundary: in an admitted DEFS, an expression that fails to evaluate at every fuel calls a
definition that is not compiled: one the boundary filter selects, or one DEFS lacks. -/
theorem failure_at_boundary (D : Defs) (hD : Admitted D) (e : Expr) (x : Nat)
    (h : ∀ n, eval D n e x = none) :
    ∃ f ∈ calls e, ∀ k body, find D f ≠ some (.compiled k body) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ f ∈ calls e, ∃ k body, find D f = some (.compiled k body) := by
    intro f hf
    apply Classical.byContradiction
    intro hn
    exact hno ⟨f, hf, fun k body hfk => hn ⟨k, body, hfk⟩⟩
  obtain ⟨r, hr⟩ := below_some D e hall
  obtain ⟨v, hv⟩ := compiled_total D hD r e hr x
  rw [h] at hv
  cases hv

/-- Where every definition DEFS holds is compiled, the boundary is empty. -/
theorem boundary_empty (D : Defs) (h : ∀ d ∈ D, ∃ k body, d.2 = .compiled k body) : boundary D = [] := by
  simp only [boundary, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro d hd
  obtain ⟨k, body, e⟩ := h d hd
  simp [e]

/-! ### Example -/

/-- A compiled double, a compiled quadruple calling it, and a registered lookup that answers nothing for 0. -/
def defs0 : Defs :=
  [("double", .compiled 0 (.add .arg .arg)), ("quad", .compiled 1 (.call "double" (.call "double" .arg))),
   ("lookup", .registered fun n => if n = 0 then none else some (n - 1))]

example : boundary defs0 = ["lookup"] := by decide
example : eval defs0 2 (.call "quad" .arg) 5 = some 20 := by decide
example : eval defs0 2 (.call "lookup" .arg) 0 = none := by decide

end Boundary
