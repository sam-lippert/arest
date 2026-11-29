/-
The paper's Corollary 7 (Enumerable host boundary): the definitions a host supplies, the registered ones, are where
unverified partial computation may enter, and nowhere else.

DEFS is a list of named definitions, each compiled (a body in a total expression language whose calls of compiled
definitions go to lower rank, its compiled call graph acyclic) or registered (host code, any partial function).
Evaluation is by fuel, as every host's mu is. A compiled body may call a registered definition: lambda's compiled
definitions call the registered platform names (storage, SQLite) throughout. Definition 10 as the paper writes it
says a compiled definition depends only on admitted total base operations and compiled definitions, so lambda is
wider than the definition, and the corollary lambda needs is the transitive one proved here: an expression all of
whose reachable definitions, through compiled bodies, are compiled evaluates within a fuel computed from it, so it is
total; and an evaluation that fails at every fuel reaches a definition that is not compiled, one the boundary filter
over DEFS selects or one DEFS lacks.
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

/-- DEFS is admitted: a compiled definition's body calls compiled definitions only of lower rank, and may call
definitions that are not compiled (registered ones) as it likes. -/
def Admitted (D : Defs) : Prop :=
  ∀ f k body, find D f = some (.compiled k body) → ∀ g ∈ calls body,
    (∃ k' b', find D g = some (.compiled k' b') ∧ k' < k) ∨ (∀ k' b', find D g ≠ some (.compiled k' b'))

/-- The definitions an expression reaches: those it calls, and those the bodies of the compiled ones it calls
reach. -/
inductive Reaches (D : Defs) : Expr → String → Prop
  | direct {e f} : f ∈ calls e → Reaches D e f
  | through {e g k body f} : g ∈ calls e → find D g = some (.compiled k body) → Reaches D body f → Reaches D e f

/-- Every definition an expression reaches is compiled. -/
def AllCompiled (D : Defs) (e : Expr) : Prop := ∀ f, Reaches D e f → ∃ k body, find D f = some (.compiled k body)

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

/-- Corollary 7, totality: in an admitted DEFS, an expression whose calls go to compiled definitions of rank below r,
and all of whose reachable definitions are compiled, evaluates within fuel r, for every argument. -/
theorem compiled_total (D : Defs) (hD : Admitted D) :
    ∀ r e, Below D r e → AllCompiled D e → ∀ x, ∃ v, eval D r e x = some v := by
  intro r
  induction r with
  | zero =>
    intro e he _ x
    induction e generalizing x with
    | const n => exact ⟨n, rfl⟩
    | arg => exact ⟨x, rfl⟩
    | add a b iha ihb =>
      obtain ⟨u, hu⟩ := iha (fun f hf => he f (by simp [calls, hf]))
        (fun f hf => by
          cases hf with
          | direct h => exact ‹AllCompiled D (.add a b)› f (.direct (by simp [calls, h]))
          | through hg hgc hr => exact ‹AllCompiled D (.add a b)› f (.through (by simp [calls, hg]) hgc hr)) x
      obtain ⟨w, hw⟩ := ihb (fun f hf => he f (by simp [calls, hf]))
        (fun f hf => by
          cases hf with
          | direct h => exact ‹AllCompiled D (.add a b)› f (.direct (by simp [calls, h]))
          | through hg hgc hr => exact ‹AllCompiled D (.add a b)› f (.through (by simp [calls, hg]) hgc hr)) x
      exact ⟨u + w, by simp only [eval] at hu hw ⊢; simp [evalE, hu, hw]⟩
    | call f a _ =>
      obtain ⟨k, body, _, hk⟩ := he f (by simp [calls])
      omega
  | succ r ihr =>
    intro e he hall x
    induction e generalizing x with
    | const n => exact ⟨n, rfl⟩
    | arg => exact ⟨x, rfl⟩
    | add a b iha ihb =>
      have hsub : ∀ (c : Expr), (∀ f ∈ calls c, f ∈ calls (.add a b)) → AllCompiled D c := by
        intro c hc f hf
        cases hf with
        | direct h => exact hall f (.direct (hc _ h))
        | through hg hgc hr => exact hall f (.through (hc _ hg) hgc hr)
      obtain ⟨u, hu⟩ := iha (fun f hf => he f (by simp [calls, hf]))
        (hsub a (fun f hf => by simp [calls, hf])) x
      obtain ⟨w, hw⟩ := ihb (fun f hf => he f (by simp [calls, hf]))
        (hsub b (fun f hf => by simp [calls, hf])) x
      exact ⟨u + w, by simp only [eval] at hu hw ⊢; simp [evalE, hu, hw]⟩
    | call f a iha =>
      have hsubA : AllCompiled D a := by
        intro g hg
        cases hg with
        | direct h => exact hall g (.direct (by simp [calls, h]))
        | through hg' hgc hr => exact hall g (.through (by simp [calls, hg']) hgc hr)
      obtain ⟨u, hu⟩ := iha (fun g hg => he g (by simp [calls, hg])) hsubA x
      obtain ⟨k, body, hf, hk⟩ := he f (by simp [calls])
      -- what the body reaches, the call reaches: all compiled
      have hallB : AllCompiled D body := fun g hg => hall g (.through (by simp [calls]) hf hg)
      -- so each of the body's calls is compiled, and admission puts it below k ≤ r
      have hb : Below D r body := fun g hg => by
        rcases hD f k body hf g hg with ⟨k', b', hg', hk'⟩ | hnc
        · exact ⟨k', b', hg', by omega⟩
        · obtain ⟨k', b', hg'⟩ := hallB g (.direct hg)
          exact absurd hg' (hnc k' b')
      obtain ⟨v, hv⟩ := ihr body hb hallB u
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

/-- Corollary 7, the boundary: in an admitted DEFS, an expression that fails to evaluate at every fuel reaches,
through compiled bodies, a definition that is not compiled: one the boundary filter selects, or one DEFS lacks. -/
theorem failure_at_boundary (D : Defs) (hD : Admitted D) (e : Expr) (x : Nat)
    (h : ∀ n, eval D n e x = none) :
    ∃ f, Reaches D e f ∧ ∀ k body, find D f ≠ some (.compiled k body) := by
  apply Classical.byContradiction
  intro hno
  have hall : AllCompiled D e := by
    intro f hf
    apply Classical.byContradiction
    intro hn
    exact hno ⟨f, hf, fun k body hfk => hn ⟨k, body, hfk⟩⟩
  obtain ⟨r, hr⟩ := below_some D e (fun f hf => hall f (.direct hf))
  obtain ⟨v, hv⟩ := compiled_total D hD r e hr hall x
  rw [h] at hv
  cases hv

/-- Where every definition DEFS holds is compiled, the boundary is empty. -/
theorem boundary_empty (D : Defs) (h : ∀ d ∈ D, ∃ k body, d.2 = .compiled k body) : boundary D = [] := by
  simp only [boundary, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro d hd
  obtain ⟨k, body, e⟩ := h d hd
  simp [e]

/-! ### Example -/

/-- A compiled double, a compiled quadruple calling it, a registered lookup that answers nothing for 0, and a compiled
definition that calls the lookup, as lambda's compiled definitions call the platform's registered names. -/
def defs0 : Defs :=
  [("double", .compiled 0 (.add .arg .arg)), ("quad", .compiled 1 (.call "double" (.call "double" .arg))),
   ("lookup", .registered fun n => if n = 0 then none else some (n - 1)),
   ("previous", .compiled 0 (.call "lookup" .arg))]

example : boundary defs0 = ["lookup"] := by decide
example : eval defs0 2 (.call "quad" .arg) 5 = some 20 := by decide
example : eval defs0 2 (.call "lookup" .arg) 0 = none := by decide
/-- A compiled definition fails where the registered one it reaches fails, and answers where it answers. -/
example : eval defs0 2 (.call "previous" .arg) 0 = none := by decide
example : eval defs0 2 (.call "previous" .arg) 5 = some 4 := by decide

end Boundary
