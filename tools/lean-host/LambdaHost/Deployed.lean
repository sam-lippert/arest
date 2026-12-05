/-
A DEPLOYED APP NEEDS NO METAMODEL. An app served with no domain evolution never changes its schema, so the cells that
hold the schema (the metamodel's populations: readings, roles, constraints, fact types) are read but never written.
A program evaluated over the store reads some of those cells; compiled against them once, it reads none, and then a
store that holds only the business cells answers it exactly as the full store answers the program.

The model. A store is a function from cell names to values. A program's reads are expressions over the argument,
constants, the contents of a named cell (fetch), any operation on two values, and a condition. A verb is a read, or a
run of writes, each storing an expression's value at a cell. `Meta` says which cells are the schema's. `spec` is the
compile against the schema: every read of a schema cell is replaced by that cell's value in the store it is compiled
against, a constant.

Proved.
  spec_eval: the compiled program answers what the program answers, over the store it was compiled against.
  spec_reads: the compiled program reads no schema cell.
  deployed_answers: so any store that agrees with that one on the business cells, whatever it holds for the schema's
    (none, in a deployment), answers the compiled program as the full store answers the program.
  run_keeps_meta: a run whose writes are all to business cells leaves every schema cell as it was.
  deployed_run: a run of writes, all to business cells, compiled once against the store it starts from and performed
    over a store that agrees on the business cells, leaves every business cell as the full run over the full store
    does, step after step: the schema the compile read is the schema at every step, as no step writes it.
-/
namespace Deployed

variable {V : Type}

/-- A program's expressions: a constant, the argument, a cell's contents, an operation, a condition. -/
inductive Expr (V : Type) where
  | const (v : V)
  | arg
  | fetch (n : String)
  | op (f : V → V → V) (a b : Expr V)
  | cond (t : V → Bool) (p a b : Expr V)

/-- A store: each cell's contents by name. -/
abbrev Store (V : Type) := String → V

/-- Evaluation over a store at an argument. -/
def eval (s : Store V) (x : V) : Expr V → V
  | .const v => v
  | .arg => x
  | .fetch n => s n
  | .op f a b => f (eval s x a) (eval s x b)
  | .cond t p a b => if t (eval s x p) then eval s x a else eval s x b

/-- The cells an expression reads. -/
def reads : Expr V → List String
  | .const _ => []
  | .arg => []
  | .fetch n => [n]
  | .op _ a b => reads a ++ reads b
  | .cond _ p a b => reads p ++ reads a ++ reads b

/-- The compile against the schema: a read of a schema cell becomes that cell's contents in `s`. -/
def spec (Meta : String → Bool) (s : Store V) : Expr V → Expr V
  | .const v => .const v
  | .arg => .arg
  | .fetch n => if Meta n then .const (s n) else .fetch n
  | .op f a b => .op f (spec Meta s a) (spec Meta s b)
  | .cond t p a b => .cond t (spec Meta s p) (spec Meta s a) (spec Meta s b)

/-- Two stores agree on the business cells. -/
def AgreeBusiness (Meta : String → Bool) (s s' : Store V) : Prop := ∀ n, Meta n = false → s n = s' n

/-- Two stores agree on the schema cells. -/
def AgreeMeta (Meta : String → Bool) (s s' : Store V) : Prop := ∀ n, Meta n = true → s n = s' n

/-- What an expression answers depends only on the cells it reads. -/
theorem eval_congr (s s' : Store V) (x : V) : ∀ e : Expr V, (∀ n ∈ reads e, s n = s' n) → eval s x e = eval s' x e
  | .const _, _ => rfl
  | .arg, _ => rfl
  | .fetch n, h => h n (by simp [reads])
  | .op f a b, h => by
      simp only [eval]
      rw [eval_congr s s' x a (fun n hn => h n (by simp [reads, hn])),
          eval_congr s s' x b (fun n hn => h n (by simp [reads, hn]))]
  | .cond t p a b, h => by
      simp only [eval]
      rw [eval_congr s s' x p (fun n hn => h n (by simp [reads, hn])),
          eval_congr s s' x a (fun n hn => h n (by simp [reads, hn])),
          eval_congr s s' x b (fun n hn => h n (by simp [reads, hn]))]

/-- The compiled program answers what the program answers, over the store it was compiled against. -/
theorem spec_eval (Meta : String → Bool) (s : Store V) (x : V) : ∀ e : Expr V, eval s x (spec Meta s e) = eval s x e
  | .const _ => rfl
  | .arg => rfl
  | .fetch n => by
      by_cases h : Meta n = true
      · simp [spec, h, eval]
      · simp [spec, h, eval]
  | .op f a b => by simp [spec, eval, spec_eval Meta s x a, spec_eval Meta s x b]
  | .cond t p a b => by
      simp [spec, eval, spec_eval Meta s x p, spec_eval Meta s x a, spec_eval Meta s x b]

/-- The compiled program reads no schema cell. -/
theorem spec_reads (Meta : String → Bool) (s : Store V) : ∀ e : Expr V, ∀ n ∈ reads (spec Meta s e), Meta n = false
  | .const _ => by simp [spec, reads]
  | .arg => by simp [spec, reads]
  | .fetch m => by
      by_cases h : Meta m = true
      · simp [spec, h, reads]
      · intro n hn
        simp [spec, h, reads] at hn
        subst hn
        simpa using h
  | .op f a b => by
      intro n hn
      simp only [spec, reads, List.mem_append] at hn
      rcases hn with hn | hn
      · exact spec_reads Meta s a n hn
      · exact spec_reads Meta s b n hn
  | .cond t p a b => by
      intro n hn
      simp only [spec, reads, List.mem_append] at hn
      rcases hn with (hn | hn) | hn
      · exact spec_reads Meta s p n hn
      · exact spec_reads Meta s a n hn
      · exact spec_reads Meta s b n hn

/-- A store that agrees with the full one on the business cells, whatever it holds for the schema's, answers the
compiled program as the full store answers the program. -/
theorem deployed_answers (Meta : String → Bool) (s s' : Store V) (hb : AgreeBusiness Meta s s') (x : V)
    (e : Expr V) : eval s' x (spec Meta s e) = eval s x e := by
  rw [← spec_eval Meta s x e]
  exact (eval_congr s s' x _ (fun n hn => hb n (spec_reads Meta s e n hn))).symm

/-- The compile reads only the schema cells: two stores that agree on them compile a program alike. -/
theorem spec_congr (Meta : String → Bool) (s s' : Store V) (hm : AgreeMeta Meta s s') :
    ∀ e : Expr V, spec Meta s e = spec Meta s' e
  | .const _ => rfl
  | .arg => rfl
  | .fetch n => by
      by_cases h : Meta n = true
      · simp [spec, h, hm n h]
      · simp [spec, h]
  | .op f a b => by simp [spec, spec_congr Meta s s' hm a, spec_congr Meta s s' hm b]
  | .cond t p a b => by
      simp [spec, spec_congr Meta s s' hm p, spec_congr Meta s s' hm a, spec_congr Meta s s' hm b]

/-- A store with one cell written. -/
def upd (s : Store V) (n : String) (v : V) : Store V := fun m => if m = n then v else s m

/-- A run of writes, each storing an expression's value, evaluated over the store as it stands, at a cell. -/
def run (x : V) : Store V → List (String × Expr V) → Store V
  | s, [] => s
  | s, (n, e) :: w => run x (upd s n (eval s x e)) w

/-- A run whose writes are all to business cells leaves every schema cell as it was. -/
theorem run_keeps_meta (Meta : String → Bool) (x : V) :
    ∀ (w : List (String × Expr V)) (s : Store V), (∀ p ∈ w, Meta p.1 = false) → AgreeMeta Meta s (run x s w)
  | [], _, _ => fun _ _ => rfl
  | (n, e) :: w, s, hw => by
      intro m hm
      have hn : Meta n = false := hw (n, e) (by simp)
      have hmn : m ≠ n := fun h => by rw [h, hn] at hm; cases hm
      have := run_keeps_meta Meta x w (upd s n (eval s x e)) (fun p hp => hw p (by simp [hp])) m hm
      show s m = run x (upd s n (eval s x e)) w m
      rw [← this]
      simp [upd, hmn]

/-- A run of writes to business cells, compiled once against the store it starts from and performed over a store
that agrees with it on the business cells, leaves every business cell as the full run over the full store does. -/
theorem deployed_run (Meta : String → Bool) (x : V) :
    ∀ (w : List (String × Expr V)) (s s' : Store V), (∀ p ∈ w, Meta p.1 = false) → AgreeBusiness Meta s s' →
      AgreeBusiness Meta (run x s w) (run x s' (w.map fun p => (p.1, spec Meta s p.2)))
  | [], _, _, _, hb => hb
  | (n, e) :: w, s, s', hw, hb => by
      simp only [List.map, run]
      have hn : Meta n = false := hw (n, e) (by simp)
      have hw' : ∀ p ∈ w, Meta p.1 = false := fun p hp => hw p (by simp [hp])
      -- the value written is the same: the deployed store answers the compiled expression as the full one
      have hv : eval s' x (spec Meta s e) = eval s x e := deployed_answers Meta s s' hb x e
      -- after the write the business cells still agree
      have hb' : AgreeBusiness Meta (upd s n (eval s x e)) (upd s' n (eval s' x (spec Meta s e))) := by
        intro m hm
        by_cases hmn : m = n
        · simp [upd, hmn, hv]
        · simp [upd, hmn, hb m hm]
      -- and the full store after the write holds the schema it started with, so compiling the rest against the
      -- store before the write is compiling it against the store after
      have hmeta : AgreeMeta Meta s (upd s n (eval s x e)) := by
        intro m hm
        have hmn : m ≠ n := fun h => by rw [h, hn] at hm; cases hm
        simp [upd, hmn]
      have hspec : (w.map fun p => (p.1, spec Meta s p.2)) =
          (w.map fun p => (p.1, spec Meta (upd s n (eval s x e)) p.2)) := by
        apply List.map_congr_left
        intro p _
        rw [spec_congr Meta s (upd s n (eval s x e)) hmeta p.2]
      rw [hspec]
      exact deployed_run Meta x w _ _ hw' hb'

end Deployed
