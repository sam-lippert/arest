import LambdaHost.Core.Tenant
import LambdaHost.Core.FactTypes
/-
THE APP AS BACKUS'S APPLICATIVE STATE TRANSITION SYSTEM (Definition 1). Backus's AST (section 14) is a state D, a
sequence whose cells, <CELL, n, c>, hold the definitions the mu reads (13.3.4, 13.3.5), and a transition: on an input x,
where the mu's meaning of SYSTEM:x under D is a pair <o, d>, the output is o and the next state d, and where it is
anything else, ⊥ among them, the output is an error and D is as it was (14.3.1). An input <RESET, y> puts y first in D
where SYSTEM is not defined, which is how a state is started, and is an ordinary input where it is (14.3.2); DEFS
answers D (14.3.3).

This module states that system over the mu (Mu.ev, Algebra.Den) and runs the app in it.
  Cells: Backus's list functions on them, ↑ (fetch), pop, purge and ↓ (store), and the definitions a state holds
    (defsOf), the first cell of a name the one the mu reads.
  Extension: a table that extends the core's by names the mu cannot otherwise resolve answers everything the core's
    answers (Den_ext), so the cells a state adds beside lambda/base's definitions leave the core's meaning as it is.
  The step (step, transit), and the runner's at fuel n, whose exhausted fuel is the error case and which, where it
    answers a pair, answers the system's (transitAt_le).
  ↑ and ↓ as FFP definitions, cell:named, cell:fetch, cell:pop and cell:store, which the mu runs over the core's forms
    and primitives, each answering as its list function says (Den_named, Den_fetch, Den_pop, Den_store).
  Fact types as FFP objects: each a cell named by the fact type, holding its players' nouns (ftCell), the signature the
    sequence of them (sigV). typed:fact and typed:all check a fact and a population against a signature, answering as
    factTypedB and typedB do (Den_typedFact, Den_typedAll).
  The app: a state runs the app of a schema S over fact types fts where its cells hold the core's table, the accessors
    and the check, FACTTYPES holding fts, and SYSTEM holding S's system program (Runs). The program reads FACTTYPES and
    FILE by name. An input typed on the fact types is create's: the output is create's verdict and the next state has
    FILE holding the population create commits (app_step), which is typed where the schema's rules derive facts of each
    fact type's arity (committedOf_typed); that state runs the app again, so every typed input is such a step. Any other
    input is refused, the error the output and the state as it was (app_refuse). RESETs of the app's cells from the
    empty state, SYSTEM last, start it (app_boot).
  A tenant is a cell holding a whole state, with definitions, fact types and a SYSTEM of its own, whose step changes
    that cell alone (Proposition 4: tenantStep_others, tenantStep_app).
  An extension to a schema S' over fact types fts' stores S''s program in SYSTEM and fts' in FACTTYPES, every other cell
    as it was, and the state runs the extended app (Corollary 6: extend_runs).

Not stated: eq:sys's routing of a REST operation to the entity it addresses, ρ(↑entity(x):D):↑op(x); the representation
the paper's create also returns, the program answering create's verdict; the schema's constraints and rules as facts of
the state that SYSTEM reads, S being the program's parameter and its fact types alone a cell; that lambda's ast:Fetch,
ast:Pop and ast:Store, which the core does not emit, answer as cell:fetch, cell:pop and cell:store do; and a step that
creates a tenant's cell.
-/

namespace Core
open Mu Algebra

namespace AST

/-! ## Cells (13.3.4) -/

/-- A cell, <CELL, n, c>: a name and its contents. -/
def cell (n : String) (c : V) : V := .q #[.s "CELL", .s n, c]

/-- The name and contents of a cell; none of any other object, of which Backus's cellname answers F. -/
def cellOf? : V → Option (String × V)
  | .q a => match a.toList with
    | [.s "CELL", .s n, c] => some (n, c)
    | _ => none
  | _ => none

theorem cellOf?_cell (n : String) (c : V) : cellOf? (cell n c) = some (n, c) := by
  simp [cellOf?, cell]

/-- ↑n: the contents of the first cell named n; none where no cell is, Backus's default #. -/
def fetch (n : String) : List V → Option V
  | [] => none
  | d :: ds => match cellOf? d with
    | some (m, c) => if m = n then some c else fetch n ds
    | none => fetch n ds

/-- pop n: the sequence without its first cell named n. -/
def pop (n : String) : List V → List V
  | [] => []
  | d :: ds => match cellOf? d with
    | some (m, _) => if m = n then ds else d :: pop n ds
    | none => d :: pop n ds

/-- purge n: the sequence without any cell named n. -/
def purge (n : String) : List V → List V
  | [] => []
  | d :: ds => match cellOf? d with
    | some (m, _) => if m = n then purge n ds else d :: purge n ds
    | none => d :: purge n ds

/-- ↓n:<x, D> = (push n)∘[1, (pop n)∘2]: a cell named n holding x first, the first other cell so named gone. -/
def store (n : String) (x : V) (D : List V) : List V := cell n x :: pop n D

theorem fetch_store (n : String) (x : V) (D : List V) : fetch n (store n x D) = some x := by
  simp [store, fetch, cellOf?_cell]

theorem fetch_pop {m n : String} (h : m ≠ n) (D : List V) : fetch m (pop n D) = fetch m D := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    cases hd : cellOf? d with
    | none => simp [pop, fetch, hd, ih]
    | some p =>
      obtain ⟨k, c⟩ := p
      by_cases hk : k = n
      · subst hk
        simp [pop, fetch, hd, Ne.symm h]
      · by_cases hkm : k = m
        · subst hkm
          simp [pop, fetch, hd, h]
        · simp [pop, fetch, hd, hk, hkm, ih]

theorem fetch_store_ne {m n : String} (h : m ≠ n) (x : V) (D : List V) : fetch m (store n x D) = fetch m D := by
  simp [store, fetch, cellOf?_cell, Ne.symm h, fetch_pop h]

theorem fetch_purge (n : String) (D : List V) : fetch n (purge n D) = none := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    cases hd : cellOf? d with
    | none => simp [purge, fetch, hd, ih]
    | some p =>
      obtain ⟨k, c⟩ := p
      by_cases hk : k = n
      · simp [purge, hd, hk, ih]
      · simp [purge, fetch, hd, hk, ih]

theorem fetch_purge_ne {m n : String} (h : m ≠ n) (D : List V) : fetch m (purge n D) = fetch m D := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    cases hd : cellOf? d with
    | none => simp [purge, fetch, hd, ih]
    | some p =>
      obtain ⟨k, c⟩ := p
      by_cases hk : k = n
      · subst hk
        simp [purge, fetch, hd, Ne.symm h, ih]
      · simp [purge, fetch, hd, hk, ih]

/-! ## The definitions a state holds (13.3.5) -/

/-- The members of a state: those of a sequence, none of an atom. -/
def cellsIn : V → List V
  | .q a => a.toList
  | _ => []

/-- The definitions a sequence of cells holds: each cell's name bound to its contents, the first cell of a name the one
read, as ↑ reads it. -/
def defsOf : List V → Defs
  | [] => {}
  | d :: ds => match cellOf? d with
    | some (n, c) => (defsOf ds).insert n c
    | none => defsOf ds

theorem defsOf_get (D : List V) (k : String) : (defsOf D)[k]? = fetch k D := by
  induction D with
  | nil => simp [defsOf, fetch]
  | cons d ds ih =>
    cases hd : cellOf? d with
    | none => simp [defsOf, fetch, hd, ih]
    | some p =>
      obtain ⟨n, c⟩ := p
      simp [defsOf, fetch, hd, ih, Std.HashMap.getElem?_insert]

/-- A table's definitions as cells. -/
def tableCells (t : Defs) : List V := t.toList.map fun p => cell p.1 p.2

theorem fetch_map_cell (l : List (String × V)) (k : String) :
    fetch k (l.map fun p => cell p.1 p.2) = (l.find? fun a => a.1 == k).map (·.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    by_cases hk : p.1 = k
    · simp [fetch, cellOf?_cell, hk]
    · simp [fetch, cellOf?_cell, hk, ih]

theorem fetch_tableCells (t : Defs) (k : String) : fetch k (tableCells t) = t[k]? := by
  rw [tableCells, fetch_map_cell]
  cases h : t.toList.find? (fun a => a.1 == k) with
  | none =>
    rw [Std.HashMap.find?_toList_eq_none_iff_contains_eq_false] at h
    simp [Std.HashMap.getElem?_eq_none_of_contains_eq_false h]
  | some p =>
    obtain ⟨k', v⟩ := p
    rw [Std.HashMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some] at h
    simp [h.2]

/-! ## A table extended by names the mu cannot otherwise resolve -/

/-- The forms the mu runs, which a sequence headed by an undefined atom names. -/
def forms : List String := ["COMP", "COND", "ALPHA", "INSERT", "WHILE"]

/-- A name the mu resolves only by a definition: not apply, no form, no primitive, and no registration. -/
def Fresh (reg : Reg) (k : String) : Prop := k ≠ "apply" ∧ k ∉ forms ∧ (∀ x, Mu.prim k x = none) ∧ reg k = none

/-- A table d₂ extends d₁ where it answers every name d₁ defines, or d₁ leaves undefined and the mu would resolve
otherwise, as d₁ does, and adds only names the mu without them cannot resolve. What the mu answers over d₁ it answers
over d₂: a run over d₁ that reads such a name fails. -/
def Extends (reg : Reg) (d₁ d₂ : Defs) : Prop := ∀ k, d₁[k]? = d₂[k]? ∨ (d₁[k]? = none ∧ Fresh reg k)

theorem ev_ext {d₁ d₂ : Defs} {reg : Reg} (h : Extends reg d₁ d₂) :
    ∀ n f x, ELe (evE d₁ reg n f x) (evE d₂ reg n f x)
  | 0, _, _ => ELe.error _ _
  | n + 1, f, x => by
    have ih : ∀ f x, ELe (evE d₁ reg n f x) (evE d₂ reg n f x) := ev_ext h n
    unfold evE
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact ELe.refl _
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      rcases h name with he | ⟨hn, ha, _, hp, hr⟩
      · rw [he]
        split
        · exact ELe.tryCatch (ih _ _) (traced_error _)
        · split
          · exact ELe.bind (ELe.refl _) fun p => by cases p; exact ih _ _
          · exact ELe.refl _
      · intro v hv
        rw [hn] at hv
        simp only [beq_iff_eq, ha, ite_false, hp x, hr] at hv
        exact nomatch hv
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · intro v hv
        exact nomatch hv
      · dsimp only
        split
        · rename_i hd _
          rcases h hd with he | ⟨hn, _, hf, _, _⟩
          · have hc : d₁.contains hd = d₂.contains hd := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, he]
            rw [hc]
            split
            · exact ih _ _
            · split
              · exact compose_mono ih _ _ _
              · exact ELe.bind (ih _ _) fun _ => by split <;> exact ih _ _
              · exact ELe.bind (ELe.refl _) fun _ =>
                  ELe.bind (ELe.mapM_array (fun _ => ih _ _) _) fun _ => ELe.refl _
              · refine ELe.bind (ELe.refl _) fun _ => ?_
                split
                · intro v hv
                  exact nomatch hv
                · exact fold_mono ih _ _ _ _
              · exact iterate_mono ih _ _ _ _ (Nat.le_refl _) _
              · exact ELe.refl _
          · have hc : d₁.contains hd = false := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, hn, Option.isSome_none]
            intro v hv
            rw [hc] at hv
            simp only [Bool.false_eq_true, ite_false] at hv
            split at hv <;> simp_all [forms]
        · exact ih _ _

/-- Den over an extended table: what the mu means over d₁, it means over d₂. -/
theorem Den_ext {d₁ d₂ : Defs} {reg : Reg} (h : Extends reg d₁ d₂) {f x v : V} (hv : Den d₁ reg f x = some v) :
    Den d₂ reg f x = some v := by
  obtain ⟨n, hn⟩ := (Den_eq_some d₁ reg).mp hv
  exact (Den_eq_some d₂ reg).mpr ⟨n, toOption_eq_some.mpr (ev_ext h n f x v (toOption_eq_some.mp hn))⟩

/-! ## The system (14.3) -/

/-- What DEFS answers at a state D (14.3.3): defs:x = D, for every x the mu applies it to. DEFS reads the state, which
none of the mu's primitives does, so a step gives it to the mu beside the host's registrations, where Mu.ev consults a
name no definition, apply or primitive resolves; a cell of D named DEFS shadows it, as a definition shadows a primitive
(13.4), and it shadows a registration of the host's. -/
def withDefs (D : V) (reg : Reg) : Reg := fun n => if n = "DEFS" then some fun _ => .ok D else reg n

/-- The definitions a state holds. -/
def defsAt (D : V) : Defs := defsOf (cellsIn D)

theorem defsAt_get (D : V) (k : String) : (defsAt D)[k]? = fetch k (cellsIn D) := defsOf_get _ _

/-- The meaning of SYSTEM:x under the state D (14.3.1): the mu's, over the definitions D holds, DEFS answering D. -/
noncomputable def sysAt (reg : Reg) (D x : V) : Option V := Den (defsAt D) (withDefs D reg) (.s "SYSTEM") x

/-- The output of a transition whose meaning is not a pair. -/
def errorOut : V := .s "ERROR"

/-- A meaning as the transition reads it: a pair <o, d> is an output and a next state. -/
def pairOf? : Option V → Option (V × V)
  | some (.q a) => match a.toList with
    | [o, d] => some (o, d)
    | _ => none
  | _ => none

/-- 14.3.1: on input x, where μ(SYSTEM:x) = <o, d>, o is the output and d the next state; where it is anything else,
⊥ included, so a computation that does not terminate, the output is an error and the state is as it was. -/
noncomputable def transit (reg : Reg) (D x : V) : V × V :=
  match pairOf? (sysAt reg D x) with
  | some od => od
  | none => (errorOut, D)

/-- The payload of an input <RESET, y>. -/
def resetOf? : V → Option V
  | .q a => match a.toList with
    | [.s "RESET", y] => some y
    | _ => none
  | _ => none

/-- Whether SYSTEM is defined in a state: a cell of it is named SYSTEM. -/
def sysDefined (D : V) : Bool := (fetch "SYSTEM" (cellsIn D)).isSome

/-- The output of a RESET that puts its payload in the state: the empty sequence, as 14.3.2 names none. -/
def resetOut : V := .q #[]

/-- 14.3.2: an input <RESET, y> is accepted at any time. (a) Where SYSTEM is defined in D, D is left as it was and y
is taken as a normal input; (b) where it is not, y is put first in D. Any other input is taken as 14.3.1 says. The step
is the state's only change, and the meaning it reads is of the state as the input found it, so a computation a RESET
aborts has changed nothing. -/
noncomputable def step (reg : Reg) (D x : V) : V × V :=
  match resetOf? x with
  | some y =>
    if sysDefined D then transit reg D y else
      match D with
      | .q a => (resetOut, .q (#[y] ++ a))
      | _ => (errorOut, D)
  | none => transit reg D x

/-- The runner's SYSTEM:x at fuel n: the n-th approximation of its meaning, past which the run answers ⊥. -/
def sysAtFuel (reg : Reg) (n : Nat) (D x : V) : Option V := den (defsAt D) (withDefs D reg) n (.s "SYSTEM") x

/-- The runner's transition at fuel n: 14.3.1 over the n-th approximation, so a run that exhausts its fuel is the
error case, the state as it was. -/
def transitAt (reg : Reg) (n : Nat) (D x : V) : V × V :=
  match pairOf? (sysAtFuel reg n D x) with
  | some od => od
  | none => (errorOut, D)

theorem transit_pair {reg : Reg} {D x o d : V} (h : sysAt reg D x = some (.q #[o, d])) :
    transit reg D x = (o, d) := by
  simp [transit, h, pairOf?]

theorem transit_error {reg : Reg} {D x : V} (h : pairOf? (sysAt reg D x) = none) : transit reg D x = (errorOut, D) := by
  simp [transit, h]

theorem transit_bot {reg : Reg} {D x : V} (h : sysAt reg D x = none) : transit reg D x = (errorOut, D) :=
  transit_error (by simp [h, pairOf?])

/-- The runner's transition, where it is not the error case, is the system's: more fuel never changes an answer. -/
theorem transitAt_le {reg : Reg} {n : Nat} {D x : V} {od : V × V} (h : pairOf? (sysAtFuel reg n D x) = some od) :
    transit reg D x = od := by
  cases hv : sysAtFuel reg n D x with
  | none => simp [hv, pairOf?] at h
  | some v =>
    have hD : sysAt reg D x = some v := den_le_Den _ _ n _ _ v hv
    simp only [transit, hD]
    rw [hv] at h
    rw [h]

theorem transitAt_out {reg : Reg} {n : Nat} {D x : V} (h : sysAtFuel reg n D x = none) :
    transitAt reg n D x = (errorOut, D) := by
  simp [transitAt, h, pairOf?]

theorem step_input {reg : Reg} {D x : V} (h : resetOf? x = none) : step reg D x = transit reg D x := by
  simp [step, h]

/-- 14.3.2 (a): where SYSTEM is defined, <RESET, y> leaves D as it was and takes y as a normal input. -/
theorem step_reset_defined {reg : Reg} {D : V} (h : sysDefined D = true) (y : V) :
    step reg D (.q #[.s "RESET", y]) = transit reg D y := by
  simp [step, resetOf?, h]

/-- 14.3.2 (b): where SYSTEM is not defined, <RESET, y> puts y first in D. -/
theorem step_reset_undefined {reg : Reg} {a : Array V} (h : sysDefined (.q a) = false) (y : V) :
    step reg (.q a) (.q #[.s "RESET", y]) = (resetOut, .q (#[y] ++ a)) := by
  simp [step, resetOf?, h]

/-- 14.3.2: where SYSTEM is not defined, <RESET, <CELL, SYSTEM, s>> defines SYSTEM to be s: the next state's SYSTEM
cell holds s, and SYSTEM:x means s:x there. -/
theorem reset_defines {reg : Reg} {a : Array V} (h : sysDefined (.q a) = false) (s : V) :
    let D' := (step reg (.q a) (.q #[.s "RESET", cell "SYSTEM" s])).2
    fetch "SYSTEM" (cellsIn D') = some s ∧ ∀ x, sysAt reg D' x = Den (defsAt D') (withDefs D' reg) s x := by
  rw [step_reset_undefined h]
  have hf : fetch "SYSTEM" (cellsIn (.q (#[cell "SYSTEM" s] ++ a))) = some s := by
    simp [cellsIn, fetch, cellOf?_cell]
  refine ⟨hf, fun x => ?_⟩
  simp only [sysAt]
  rw [Den_def _ _ (by rw [defsAt_get]; exact hf)]

/-- None of the mu's primitives is named SYSTEM or DEFS. -/
theorem prim_system (x : V) : Mu.prim "SYSTEM" x = none := rfl

theorem prim_defs (x : V) : Mu.prim "DEFS" x = none := rfl

/-- 14.3.2: where SYSTEM is not defined, and no registration of the host's is so named, an ordinary input means ⊥, so
the output is an error and the state is as it was. -/
theorem step_undefined {reg : Reg} {D x : V} (hs : sysDefined D = false) (hr : reg "SYSTEM" = none)
    (hx : resetOf? x = none) : step reg D x = (errorOut, D) := by
  rw [step_input hx]
  apply transit_bot
  have hn : (defsAt D)["SYSTEM"]? = none := by
    rw [defsAt_get]
    simpa [sysDefined] using hs
  simp only [sysAt]
  rw [Den_prim _ _ hn (by decide)]
  simp [primOr, prim_system, withDefs, hr, Except.toOption]
  rfl

/-- 14.3.3: defs:x = D for every x, where no cell of D is named DEFS. -/
theorem Den_defs {reg : Reg} {D : V} (h : fetch "DEFS" (cellsIn D) = none) (x : V) :
    Den (defsAt D) (withDefs D reg) (.s "DEFS") x = some D := by
  rw [Den_prim _ _ (by rw [defsAt_get]; exact h) (by decide)]
  simp [primOr, prim_defs, withDefs, Except.toOption]

/-! ## ↑ and ↓ as FFP definitions (13.3.4)

Backus writes cellname, fetch, pop and store as FP definitions, each per name n. Here each takes the name as its first
operand: cell:named answers whether <n, d> holds a cell d named n, cell:fetch answers ↑n:D of <n, D>, cell:pop answers
pop n:D, and cell:store answers ↓n:<x, D> of <n, x, D>. Each is a definition the mu runs, over the forms and primitives
of the core's table, and each answers as the list function above says (Den_named, Den_fetch, Den_pop, Den_store). -/

/-- Whether d is a cell named n, as cell:named answers it. -/
def isNamed (n : String) (d : V) : Bool :=
  match cellOf? d with
  | some (m, _) => m == n
  | none => false

theorem fetch_append (n : String) (l₁ l₂ : List V) : fetch n (l₁ ++ l₂) = (fetch n l₁).or (fetch n l₂) := by
  induction l₁ with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, fetch]
    split
    · split <;> simp [ih]
    · exact ih

theorem fetch_eq_none {n : String} {l : List V} : fetch n l = none ↔ ∀ d ∈ l, isNamed n d = false := by
  induction l with
  | nil => simp [fetch]
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← ih]
    unfold isNamed
    simp only [fetch]
    split
    · rename_i m c hd
      by_cases hm : m = n
      · simp [hd, hm]
      · simp [hd, hm]
    · rename_i hd
      simp [hd]

/-- cellname n (13.3.4): atom → F; eq∘[length, 3̄] → and∘[eq∘[1, CELL̄], eq∘[2, n̄]]; F, of the cell <n, d> names. -/
def namedBody : V :=
  form "COND" [form "COMP" [.s "atom", .n 2], form "CONST" [Mu.F],
    form "COND" [form "COMP" [.s "eq", form "CONS" [form "COMP" [.s "length", .n 2], form "CONST" [.n 3]]],
      form "COMP" [.s "and", form "CONS" [form "COMP" [.s "eq", form "CONS" [form "COMP" [.n 1, .n 2],
        form "CONST" [.s "CELL"]]], form "COMP" [.s "eq", form "CONS" [form "COMP" [.n 2, .n 2], .n 1]]]],
      form "CONST" [Mu.F]]]

/-- ↑n of <n, D>: null∘2 → #̄; cell:named∘[1, 1∘2] → 3∘1∘2; cell:fetch∘[1, tl∘2]. -/
def fetchBody : V :=
  form "COND" [form "COMP" [.s "null", .n 2], form "CONST" [.s "#"],
    form "COND" [form "COMP" [.s "cell:named", form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]],
      form "COMP" [.n 3, .n 1, .n 2],
      form "COMP" [.s "cell:fetch", form "CONS" [.n 1, form "COMP" [.s "tl", .n 2]]]]]

/-- pop n of <n, D>: null∘2 → 2; cell:named∘[1, 1∘2] → tl∘2; apndl∘[1∘2, cell:pop∘[1, tl∘2]]. -/
def popBody : V :=
  form "COND" [form "COMP" [.s "null", .n 2], .n 2,
    form "COND" [form "COMP" [.s "cell:named", form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]],
      form "COMP" [.s "tl", .n 2],
      form "COMP" [.s "apndl", form "CONS" [form "COMP" [.n 1, .n 2],
        form "COMP" [.s "cell:pop", form "CONS" [.n 1, form "COMP" [.s "tl", .n 2]]]]]]]

/-- ↓n of <n, x, D> = (push n)∘[2, (pop n)∘[1, 3]]: apndl∘[[CELL̄, 1, 2], cell:pop∘[1, 3]]. -/
def storeBody : V :=
  form "COMP" [.s "apndl", form "CONS" [form "CONS" [form "CONST" [.s "CELL"], .n 1, .n 2],
    form "COMP" [.s "cell:pop", form "CONS" [.n 1, .n 3]]]]

/-- The definitions of ↑ and ↓ as cells. -/
def accessCells : List V :=
  [cell "cell:named" namedBody, cell "cell:fetch" fetchBody, cell "cell:pop" popBody, cell "cell:store" storeBody]

/-! ## Fact types as cells, and the check of a fact against them

A signature's fact types are FFP objects of the state: each a cell named by the fact type, holding the nouns of its
players (ftCell), the signature the sequence of them (sigV), which ↑ reads as sigOf does (fetch_sig). typed:fact checks
a fact against the fact type the signature declares of its name, and typed:all a population, each answering as
factTypedB and typedB say (Den_typedFact, Den_typedAll). -/

/-- A noun as an object: the sequence of its words. -/
def nounV (w : List String) : V := .q (w.map V.s).toArray

/-- What a fact type's cell holds: the sequence of its players' nouns, one for each role. -/
def playersV (ft : FactType) : V := .q (ft.players.map nounV).toArray

/-- A fact type as a cell: named by the fact type, holding its players' nouns. -/
def ftCell (ft : FactType) : V := cell ft.name (playersV ft)

/-- A signature as an object: the sequence of its fact types' cells. -/
def sigV (fts : List FactType) : V := .q (fts.map ftCell).toArray

theorem fetch_sig (fts : List FactType) (n : String) : fetch n (fts.map ftCell) = (sigOf fts n).map playersV := by
  induction fts with
  | nil => rfl
  | cons ft rest ih =>
    simp only [List.map_cons, fetch, ftCell, cellOf?_cell, sigOf, List.find?_cons] at ih ⊢
    by_cases h : ft.name = n
    · simp [h]
    · have hb : (ft.name == n) = false := by simpa using h
      simp [h, hb, ih]

/-- The fact type a signature declares of a fact's name, on <SIG, f>: cell:fetch∘[1∘2, 1]. -/
def lookV : V := form "COMP" [.s "cell:fetch", form "CONS" [form "COMP" [.n 1, .n 2], .n 1]]

/-- typed:fact of <SIG, f>, f a fact <n, v₁, …, vₖ>: atom∘look → T̄; eq∘[length∘tl∘2, length∘look], look the players
of the fact type SIG declares of n, # where it declares none. -/
def typedFactBody : V :=
  form "COND" [form "COMP" [.s "atom", lookV], form "CONST" [Mu.T],
    form "COMP" [.s "eq", form "CONS" [form "COMP" [.s "length", .s "tl", .n 2], form "COMP" [.s "length", lookV]]]]

/-- typed:all of <SIG, P>: null∘2 → T̄; and∘[typed:fact∘[1, 1∘2], typed:all∘[1, tl∘2]]. -/
def typedAllBody : V :=
  form "COND" [form "COMP" [.s "null", .n 2], form "CONST" [Mu.T],
    form "COMP" [.s "and", form "CONS" [
      form "COMP" [.s "typed:fact", form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]],
      form "COMP" [.s "typed:all", form "CONS" [.n 1, form "COMP" [.s "tl", .n 2]]]]]]

/-- The definitions of the check as cells. -/
def typeCells : List V := [cell "typed:fact" typedFactBody, cell "typed:all" typedAllBody]

/-- A fact as an object: its fact type's name, then its values. -/
theorem fact_toV (f : Fact) : (Fact.obj f).toV = .q (.s f.1 :: f.2.map V.s).toArray := by
  obtain ⟨n, vs⟩ := f
  simp only [Fact.obj, Obj.toV, Obj.toVL]
  congr
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Obj.toVL, Obj.toV, ih]

/-- A population as an object: the sequence of its facts. -/
theorem popObj_toV (P : List Fact) : (popObj P).toV = .q (P.map fun f => (Fact.obj f).toV).toArray := by
  simp only [popObj, Obj.toV]
  congr
  induction P with
  | nil => rfl
  | cons f fs ih => simp [Obj.toVL, ih]

theorem cellOf?_eq_some {d : V} {m : String} {c : V} (h : cellOf? d = some (m, c)) : d = cell m c := by
  unfold cellOf? at h
  split at h
  · rename_i a
    split at h
    · rename_i n c' hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨l⟩ := a
      simp only at hl
      subst hl
      rfl
    · cases h
  · cases h

theorem isNamed_true {n : String} {d : V} (h : isNamed n d = true) : ∃ c, d = cell n c := by
  unfold isNamed at h
  split at h
  · rename_i m c hd
    simp at h
    subst h
    exact ⟨c, cellOf?_eq_some hd⟩
  · cases h

theorem fetch_named {n : String} {c : V} (ds : List V) : fetch n (cell n c :: ds) = some c := by
  simp [fetch, cellOf?_cell]

theorem fetch_not_named {n : String} {d : V} (h : isNamed n d = false) (ds : List V) :
    fetch n (d :: ds) = fetch n ds := by
  unfold isNamed at h
  simp only [fetch]
  split
  · rename_i m c hd
    rw [hd] at h
    simp at h
    simp [h]
  · rfl

theorem pop_named {n : String} {c : V} (ds : List V) : pop n (cell n c :: ds) = ds := by
  simp [pop, cellOf?_cell]

theorem pop_not_named {n : String} {d : V} (h : isNamed n d = false) (ds : List V) :
    pop n (d :: ds) = d :: pop n ds := by
  unfold isNamed at h
  simp only [pop]
  split
  · rename_i m c hd
    rw [hd] at h
    simp at h
    simp [h]
  · rfl

/-- A table that runs ↑, ↓ and the check: the core's forms and primitives, and the six definitions. -/
structure CellDefs (defs : Defs) : Prop where
  core : CoreDefs defs
  atom : defs["atom"]? = none
  named : defs["cell:named"]? = some namedBody
  fetch : defs["cell:fetch"]? = some fetchBody
  pop : defs["cell:pop"]? = some popBody
  store : defs["cell:store"]? = some storeBody
  typedFact : defs["typed:fact"]? = some typedFactBody
  typedAll : defs["typed:all"]? = some typedAllBody

section access
variable {defs : Defs} {reg : Reg} (hc : CellDefs defs)
include hc

theorem Den_atomV (x : V) : Den defs reg (.s "atom") x = some (Mu.tv (match x with | .q _ => false | _ => true)) :=
  Den_native hc.atom (by decide) rfl

theorem Den_eqV (a b : V) : Den defs reg (.s "eq") (.q #[a, b]) = some (Mu.tv (veq a b)) :=
  Den_native hc.core.eq (by decide) (by simp [Mu.prim, pair, seq]; rfl)

theorem Den_lengthV (a : Array V) : Den defs reg (.s "length") (.q a) = some (.n a.size) :=
  Den_native hc.core.length (by decide) (by simp [Mu.prim, seq]; rfl)

theorem Den_andV (a b : V) : Den defs reg (.s "and") (.q #[a, b]) = some (Mu.tv (isT a && isT b)) :=
  Den_native hc.core.and (by decide) (by simp [Mu.prim, pair, seq]; rfl)

theorem Den_nullV (a : Array V) : Den defs reg (.s "null") (.q a) = some (Mu.tv (a.size == 0)) :=
  Den_native hc.core.null (by decide) rfl

theorem Den_tlV (d : V) (ds : List V) : Den defs reg (.s "tl") (.q (d :: ds).toArray) = some (.q ds.toArray) := by
  refine Den_native hc.core.base.tl (by decide) ?_
  simp [Mu.prim, seq, List.extract_toArray, List.take_of_length_le]; rfl

theorem Den_apndlV (h : V) (t : List V) :
    Den defs reg (.s "apndl") (.q #[h, .q t.toArray]) = some (.q (h :: t).toArray) := by
  refine Den_native hc.core.apndl (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

omit hc in
theorem isT_tv (b : Bool) : isT (Mu.tv b) = b := by cases b <;> rfl

/-- Whether a value is the atom t. -/
def isAtom (x : V) (t : String) : Bool :=
  match x with
  | .s u => u == t
  | _ => false

omit hc in
theorem veq_s (x : V) (t : String) : veq x (.s t) = isAtom x t := by
  cases x <;> simp [veq, isAtom]

omit hc in
theorem isNamed_three (n : String) (x y z : V) :
    isNamed n (.q #[x, y, z]) = (isAtom x "CELL" && isAtom y n) := by
  cases x with
  | s t =>
    by_cases ht : t = "CELL"
    · subst ht
      cases y <;> simp [isNamed, cellOf?, isAtom]
    · cases y <;> simp [isNamed, cellOf?, isAtom, ht]
  | n _ => simp [isNamed, cellOf?, isAtom]
  | q _ => simp [isNamed, cellOf?, isAtom]

omit hc in
theorem isNamed_size {n : String} {a : Array V} (h : a.size ≠ 3) : isNamed n (.q a) = false := by
  obtain ⟨l⟩ := a
  match l, h with
  | [], _ => simp [isNamed, cellOf?]
  | [_], _ => simp [isNamed, cellOf?]
  | [_, _], _ => simp [isNamed, cellOf?]
  | _ :: _ :: _ :: _ :: _, _ => simp [isNamed, cellOf?]
  | [_, _, _], h => exact absurd rfl h

omit hc in
theorem Den_sel_1 (a b c : V) : Den defs reg (.n 1) (.q #[a, b, c]) = some a := by rw [Den_sel]; rfl
omit hc in
theorem Den_sel_2 (a b c : V) : Den defs reg (.n 2) (.q #[a, b, c]) = some b := by rw [Den_sel]; rfl
omit hc in
theorem Den_sel_3 (a b c : V) : Den defs reg (.n 3) (.q #[a, b, c]) = some c := by rw [Den_sel]; rfl
omit hc in
theorem Den_sel_head (d : V) (ds : List V) : Den defs reg (.n 1) (.q (d :: ds).toArray) = some d := by
  rw [Den_sel]
  simp [select, show ¬ ((ds.length : Int) + 1 < 1) by omega]

/-- cell:named answers whether d is a cell named n. -/
theorem Den_named (n : String) (d : V) :
    Den defs reg (.s "cell:named") (.q #[.s n, d]) = some (Mu.tv (isNamed n d)) := by
  have hb := hc.core.base
  rw [Den_def _ _ hc.named, namedBody, Den_cond _ _ hb.cond]
  simp only [Den_comp _ _ hb.comp, compL, Den_sel2, Option.bind_eq_bind, Option.bind_some,
    Den_atomV hc]
  cases d with
  | s t => simp [isNamed, cellOf?, Den_const reg hb, Mu.tv, Mu.T, isT]
  | n k => simp [isNamed, cellOf?, Den_const reg hb, Mu.tv, Mu.T, isT]
  | q a =>
    simp only [isT_tv, Bool.false_eq_true, ite_false, Den_cond _ _ hb.cond, Den_comp _ _ hb.comp, compL,
      Option.bind_eq_bind, Option.bind_some, Den_cons reg hb, List.mapM_cons, List.mapM_nil,
      Den_sel2, Den_lengthV hc, Den_const reg hb, Option.map_some]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_eqV hc, isT_tv]
    by_cases h3 : a.size = 3
    · obtain ⟨l⟩ := a
      match l, h3 with
      | [x, y, z], _ =>
        simp [veq, Den_cons reg hb, Den_comp _ _ hb.comp, compL, Den_sel_1, Den_sel_2, Den_sel_head, Den_sel1,
          Den_sel2, Den_const reg hb, Den_eqV hc, Den_andV hc, isT_tv, isNamed_three, veq_s]
    · simp [veq, h3, isNamed_size h3, Den_const reg hb, Mu.tv, show ¬ ((a.size : Int) = 3) by omega]

/-- [1, 1∘2] and [1, tl∘2] of <a, D>, D a sequence with a first member. -/
theorem Den_nameHead (a d : V) (ds : List V) :
    Den defs reg (form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]) (.q #[a, .q (d :: ds).toArray]) =
      some (.q #[a, d]) := by
  have hb := hc.core.base
  rw [Den_cons reg hb]
  simp [Den_comp _ _ hb.comp, compL, Den_sel1, Den_sel2, Den_sel_head]

theorem Den_nameTail (a d : V) (ds : List V) :
    Den defs reg (form "CONS" [.n 1, form "COMP" [.s "tl", .n 2]]) (.q #[a, .q (d :: ds).toArray]) =
      some (.q #[a, .q ds.toArray]) := by
  have hb := hc.core.base
  rw [Den_cons reg hb]
  simp [Den_comp _ _ hb.comp, compL, Den_sel1, Den_sel2, Den_tlV hc]

theorem Den_null2 (n : V) (l : List V) :
    Den defs reg (form "COMP" [.s "null", .n 2]) (.q #[n, .q l.toArray]) = some (Mu.tv l.isEmpty) := by
  have hb := hc.core.base
  rw [Den_comp _ _ hb.comp]
  simp [compL, Den_sel2, Den_nullV hc]
  cases l <;> rfl

theorem Den_namedHead (n : String) (d : V) (ds : List V) :
    Den defs reg (form "COMP" [.s "cell:named", form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]])
      (.q #[.s n, .q (d :: ds).toArray]) = some (Mu.tv (isNamed n d)) := by
  rw [Den_comp _ _ hc.core.base.comp]
  simp [compL, Den_nameHead hc, Den_named hc]

/-- cell:fetch answers ↑n:D: the contents of the first cell named n, # where none is. -/
theorem Den_fetch (n : String) : ∀ l : List V,
    Den defs reg (.s "cell:fetch") (.q #[.s n, .q l.toArray]) = some ((fetch n l).getD (.s "#"))
  | [] => by
    have hb := hc.core.base
    rw [Den_def _ _ hc.fetch, fetchBody, Den_cond _ _ hb.cond, Den_null2 hc]
    simp [Den_const reg hb, fetch, Mu.tv, Mu.T, isT]
  | d :: ds => by
    have hb := hc.core.base
    have ih := Den_fetch n ds
    rw [Den_def _ _ hc.fetch, fetchBody, Den_cond _ _ hb.cond, Den_null2 hc]
    simp only [List.isEmpty_cons, isT_tv, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cond _ _ hb.cond, Den_namedHead hc]
    simp only [Option.bind_eq_bind, Option.bind_some, isT_tv]
    cases hnm : isNamed n d with
    | true =>
      obtain ⟨c, rfl⟩ := isNamed_true hnm
      rw [fetch_named]
      simp [Den_comp _ _ hb.comp, compL, Den_sel2, Den_sel_head, cell, Den_sel_3]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_nameTail hc, ih, fetch_not_named hnm]

/-- cell:pop answers pop n:D: D without its first cell named n. -/
theorem Den_pop (n : String) : ∀ l : List V,
    Den defs reg (.s "cell:pop") (.q #[.s n, .q l.toArray]) = some (.q (pop n l).toArray)
  | [] => by
    have hb := hc.core.base
    rw [Den_def _ _ hc.pop, popBody, Den_cond _ _ hb.cond, Den_null2 hc]
    simp [Den_sel2, pop, Mu.tv, Mu.T, isT]
  | d :: ds => by
    have hb := hc.core.base
    have ih := Den_pop n ds
    rw [Den_def _ _ hc.pop, popBody, Den_cond _ _ hb.cond, Den_null2 hc]
    simp only [List.isEmpty_cons, isT_tv, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cond _ _ hb.cond, Den_namedHead hc]
    simp only [Option.bind_eq_bind, Option.bind_some, isT_tv]
    cases hnm : isNamed n d with
    | true =>
      obtain ⟨c, rfl⟩ := isNamed_true hnm
      simp [Den_comp _ _ hb.comp, compL, Den_sel2, Den_tlV hc, pop_named]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [Den_comp _ _ hb.comp, pop_not_named hnm]
      simp only [compL, Option.bind_eq_bind, Option.bind_some]
      rw [Den_cons reg hb]
      simp [Den_comp _ _ hb.comp, compL, Den_sel_head, Den_sel2, Den_nameTail hc, ih, Den_apndlV hc]

/-- cell:store answers ↓n:<x, D>: a cell named n holding x first, and the first other cell so named gone. -/
theorem Den_store (n : String) (x : V) (l : List V) :
    Den defs reg (.s "cell:store") (.q #[.s n, x, .q l.toArray]) = some (.q (store n x l).toArray) := by
  have hb := hc.core.base
  rw [Den_def _ _ hc.store, storeBody, Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  have h1 : Den defs reg (form "CONS" [form "CONST" [.s "CELL"], .n 1, .n 2]) (.q #[.s n, x, .q l.toArray]) =
      some (cell n x) := by
    rw [Den_cons reg hb]
    simp [Den_const reg hb, Den_sel_1, Den_sel_2, cell]
  have h2 : Den defs reg (form "COMP" [.s "cell:pop", form "CONS" [.n 1, .n 3]]) (.q #[.s n, x, .q l.toArray]) =
      some (.q (pop n l).toArray) := by
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons reg hb]
    simp [Den_sel_1, Den_sel_3, Den_pop hc]
  simp [h1, h2, Den_apndlV hc, store]
/-- look answers the players of the fact type the signature declares of a fact's name, # where it declares none. -/
theorem Den_look (fts : List FactType) (n : String) (vs : List V) :
    Den defs reg lookV (.q #[sigV fts, .q (.s n :: vs).toArray]) =
      some (((sigOf fts n).map playersV).getD (.s "#")) := by
  have hb := hc.core.base
  rw [lookV, Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  have h1 : Den defs reg (form "COMP" [.n 1, .n 2]) (.q #[sigV fts, .q (.s n :: vs).toArray]) = some (.s n) := by
    rw [Den_comp _ _ hb.comp]
    simp [compL, Den_sel2, Den_sel_head]
  simp only [List.mapM_cons, List.mapM_nil, h1, Den_sel1]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [sigV, show ([V.s n, V.q (fts.map ftCell).toArray] : List V).toArray = #[V.s n, .q (fts.map ftCell).toArray]
    from rfl, Den_fetch hc, fetch_sig]

/-- typed:fact answers whether a fact is typed on the signature. -/
theorem Den_typedFact (fts : List FactType) (f : Fact) :
    Den defs reg (.s "typed:fact") (.q #[sigV fts, (Fact.obj f).toV]) = some (Mu.tv (factTypedB fts f)) := by
  have hb := hc.core.base
  rw [fact_toV, Den_def _ _ hc.typedFact, typedFactBody, Den_cond _ _ hb.cond, Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_look hc]
  simp only [Option.bind_some, Den_atomV hc]
  unfold factTypedB
  cases hs : sigOf fts f.1 with
  | none => simp [Den_const reg hb, Mu.tv, Mu.T, isT]
  | some ft =>
    simp only [Option.map_some, Option.getD_some, playersV, isT_tv, Bool.false_eq_true, ite_false]
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons reg hb]
    have hl : Den defs reg (form "COMP" [.s "length", .s "tl", .n 2])
        (.q #[sigV fts, .q (.s f.1 :: f.2.map V.s).toArray]) = some (.n f.2.length) := by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_sel2, Den_tlV hc, Den_lengthV hc]
    have hr : Den defs reg (form "COMP" [.s "length", lookV])
        (.q #[sigV fts, .q (.s f.1 :: f.2.map V.s).toArray]) = some (.n ft.arity) := by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_look hc, hs, playersV, Den_lengthV hc, FactType.arity]
    simp only [List.mapM_cons, List.mapM_nil, hl, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    rw [show ([V.n f.2.length, V.n ft.arity] : List V).toArray = #[.n f.2.length, .n ft.arity] from rfl, Den_eqV hc]
    congr 2
    simp only [veq]
    cases h : (f.2.length == ft.arity) <;> simp_all [beq_iff_eq, beq_eq_false_iff_ne] <;> omega

/-- typed:all answers whether a population is typed on the signature. -/
theorem Den_typedAll (fts : List FactType) : ∀ P : List Fact,
    Den defs reg (.s "typed:all") (.q #[sigV fts, .q (P.map fun f => (Fact.obj f).toV).toArray]) =
      some (Mu.tv (typedB fts P))
  | [] => by
    have hb := hc.core.base
    rw [Den_def _ _ hc.typedAll, typedAllBody, Den_cond _ _ hb.cond]
    simp [Den_null2 hc, Den_const reg hb, typedB, Mu.tv, Mu.T, isT]
  | f :: fs => by
    have hb := hc.core.base
    have ih := Den_typedAll fts fs
    rw [Den_def _ _ hc.typedAll, typedAllBody, Den_cond _ _ hb.cond]
    rw [show (List.map (fun f => (Fact.obj f).toV) (f :: fs)) = (Fact.obj f).toV :: fs.map fun f => (Fact.obj f).toV
      from rfl, Den_null2 hc]
    simp only [List.isEmpty_cons, isT_tv, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some]
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons reg hb]
    have h1 : Den defs reg (form "COMP" [.s "typed:fact", form "CONS" [.n 1, form "COMP" [.n 1, .n 2]]])
        (.q #[sigV fts, .q ((Fact.obj f).toV :: fs.map fun f => (Fact.obj f).toV).toArray]) =
          some (Mu.tv (factTypedB fts f)) := by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_nameHead hc, Den_typedFact hc]
    have h2 : Den defs reg (form "COMP" [.s "typed:all", form "CONS" [.n 1, form "COMP" [.s "tl", .n 2]]])
        (.q #[sigV fts, .q ((Fact.obj f).toV :: fs.map fun f => (Fact.obj f).toV).toArray]) =
          some (Mu.tv (typedB fts fs)) := by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_nameTail hc, ih]
    simp [h1, h2, Den_andV hc, isT_tv, typedB]

end access

/-! ## The app as an AST system (Definition 1) -/

/-- The names an app's state adds to the core's table: FILE, SYSTEM, FACTTYPES, the four accessors and the check. -/
def appNames : List String :=
  ["FILE", "SYSTEM", "FACTTYPES", "cell:named", "cell:fetch", "cell:pop", "cell:store", "typed:fact", "typed:all"]

/-- The definitions an app's state holds beside the core's table: the accessors and the check. -/
def defCells : List V := accessCells ++ typeCells

/-- Create at FILE, of input x at state D = defs:x: create over the population ↑FILE:D and the input x answers
<P'', v>, and the answer is <v, ↓FILE:<P'', D>>, the verdict the output and the state with FILE holding P'' the next:
[2∘1, cell:store∘[FILĒ, 1∘1, 2]] ∘ [create∘[cell:fetch∘[FILĒ, 2], 1], 2] ∘ [id, DEFS]. -/
def mainV (S : CSchema) : V :=
  form "COMP" [
    form "CONS" [form "COMP" [.n 2, .n 1],
      form "COMP" [.s "cell:store", form "CONS" [form "CONST" [.s "FILE"], form "COMP" [.n 1, .n 1], .n 2]]],
    form "CONS" [form "COMP" [createWV S,
      form "CONS" [form "COMP" [.s "cell:fetch", form "CONS" [form "CONST" [.s "FILE"], .n 2]], .n 1]], .n 2],
    form "CONS" [.s "id", .s "DEFS"]]

/-- Whether the input is typed on the fact types ↑FACTTYPES:D: typed:all∘[cell:fetch∘[FACTTYPES̄, DEFS], id]. -/
def checkV : V :=
  form "COMP" [.s "typed:all",
    form "CONS" [form "COMP" [.s "cell:fetch", form "CONS" [form "CONST" [.s "FACTTYPES"], .s "DEFS"]], .s "id"]]

/-- The app's system program: check → create at FILE; F̄. An input typed on the state's fact types is create's; any
other answers F, which is no pair, so the step's output is the error and the state is as it was (14.3.1). -/
def systemV (S : CSchema) : V := form "COND" [checkV, mainV S, form "CONST" [Mu.F]]

/-- A state, as its cells, that runs the app of schema S over the fact types fts: every name but the app's own is
defined as the core's table defines it, so DEFS is not, nor any name the table leaves to the mu; SYSTEM holds S's
system program, FACTTYPES the fact types, and the accessors and the check their definitions. Where the cells are in the
state, and in what order, is not asked: SYSTEM reads FILE and FACTTYPES by name. -/
structure Runs (S : CSchema) (fts : List FactType) (l : List V) : Prop where
  core : ∀ k, k ∉ appNames → fetch k l = coreTable[k]?
  sys : fetch "SYSTEM" l = some (systemV S)
  sig : fetch "FACTTYPES" l = some (sigV fts)
  named : fetch "cell:named" l = some namedBody
  fetchc : fetch "cell:fetch" l = some fetchBody
  popc : fetch "cell:pop" l = some popBody
  storec : fetch "cell:store" l = some storeBody
  typedFact : fetch "typed:fact" l = some typedFactBody
  typedAll : fetch "typed:all" l = some typedAllBody

set_option maxRecDepth 4000 in
theorem coreTable_appNames : ∀ k ∈ appNames, coreTable[k]? = none := by
  simp only [appNames, List.mem_cons, List.mem_nil_iff, or_false]
  rintro k (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

theorem fresh_appNames : ∀ k ∈ appNames, Fresh (fun _ => none) k := by
  simp only [appNames, List.mem_cons, List.mem_nil_iff, or_false]
  rintro k (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide, fun _ => rfl, rfl⟩

theorem defsOf_runs {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) (k : String) :
    (defsOf l)[k]? = if k ∈ appNames then fetch k l else coreTable[k]? := by
  rw [defsOf_get]
  split
  · rfl
  · exact hl.core k ‹_›

/-- The cells extend the core's table by fresh names alone. -/
theorem Runs.ext {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) :
    Extends (fun _ => none) coreTable (defsOf l) := by
  intro k
  by_cases hk : k ∈ appNames
  · exact .inr ⟨coreTable_appNames k hk, fresh_appNames k hk⟩
  · exact .inl (by rw [defsOf_runs hl, ite_eq_right hk])

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The definitions of such a state meet DedupDefs: the core's table's, and what the mu runs over the table it runs over
them. -/
theorem Runs.dedupDefs {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) : DedupDefs (defsOf l) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun p _ x w h => Den_ext hl.ext (den_le_Den coreTable _ givenFuel (givenV p) x w h)⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    (rw [defsOf_runs hl, ite_eq_right (by decide)]
     simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

theorem Runs.cellDefs {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) : CellDefs (defsOf l) :=
  ⟨⟨hl.dedupDefs.toBaseDefs, fun x v h => Den_ext hl.ext (dedupTable_core.keyedD x v h),
    fun x v h => Den_ext hl.ext (dedupTable_core.atKeyD x v h),
    fun x v h => Den_ext hl.ext (dedupTable_core.hasKeyD x v h)⟩,
    hl.dedupDefs.atom, by rw [defsOf_get, hl.named], by rw [defsOf_get, hl.fetchc],
    by rw [defsOf_get, hl.popc], by rw [defsOf_get, hl.storec], by rw [defsOf_get, hl.typedFact],
    by rw [defsOf_get, hl.typedAll]⟩

set_option maxRecDepth 4000 in
theorem Runs.noDefs {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) : fetch "DEFS" l = none := by
  rw [hl.core _ (by decide)]
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

/-- A state that agrees with one running the app at every cell but FILE runs it. -/
theorem Runs.congr {S : CSchema} {fts : List FactType} {l l' : List V} (hl : Runs S fts l)
    (h : ∀ k, k ≠ "FILE" → fetch k l' = fetch k l) : Runs S fts l' where
  core k hk := by rw [h k (by rintro rfl; exact hk (by decide)), hl.core k hk]
  sys := by rw [h _ (by decide), hl.sys]
  sig := by rw [h _ (by decide), hl.sig]
  named := by rw [h _ (by decide), hl.named]
  fetchc := by rw [h _ (by decide), hl.fetchc]
  popc := by rw [h _ (by decide), hl.popc]
  storec := by rw [h _ (by decide), hl.storec]
  typedFact := by rw [h _ (by decide), hl.typedFact]
  typedAll := by rw [h _ (by decide), hl.typedAll]

/-- A store at FILE leaves a state that runs the app running it: only FILE's contents change. -/
theorem Runs.store {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) (x : V) :
    Runs S fts (store "FILE" x l) :=
  hl.congr fun _ hk => fetch_store_ne hk _ _

/-- The population create commits: the closed population where it validates, P where it does not. -/
def committedOf (S : CSchema) (P I : List Fact) : List Fact :=
  if validSpec S (modelSpec S (entered S.lv (P ++ I))) then modelSpec S (entered S.lv (P ++ I)) else P

/-- Create's verdict: T where the closed population validates, F where it does not. -/
def verdictOf (S : CSchema) (P I : List Fact) : Obj :=
  if validSpec S (modelSpec S (entered S.lv (P ++ I))) then T else F

theorem createWSpec_eq (S : CSchema) (P I : List Fact) :
    createWSpec S P I = .q [popObj (committedOf S P I), verdictOf S P I] := by
  unfold createWSpec committedOf verdictOf
  dsimp only
  split <;> rfl

/-- What create commits from a typed population and a typed input is typed, where the schema's rules and aggregates
derive facts of each fact type's arity. -/
theorem committedOf_typed {S : CSchema} {fts : List FactType} (hRt : RulesTyped fts S.rules)
    (hAt : AggsTyped fts S.aggs) {P I : List Fact} (hP : TypedOn fts P) (hI : TypedOn fts I) :
    TypedOn fts (committedOf S P I) := by
  unfold committedOf
  split
  · exact modelSpec_typedOn hRt hAt _ (typedOn_entered _ (typedOn_append hP hI))
  · exact hP

/-- A population is no RESET: its members are facts, each a sequence. -/
theorem resetOf?_popObj (I : List Fact) : resetOf? (popObj I).toV = none := by
  cases I with
  | nil => rfl
  | cons f fs => simp [resetOf?, popObj, Obj.toV, Obj.toVL, Fact.obj]

/-- The check answers whether the input is typed on the state's fact types. -/
theorem Den_check (reg : Reg) {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) (I : List Fact) :
    Den (defsOf l) (withDefs (.q l.toArray) reg) checkV (popObj I).toV = some (Mu.tv (typedB fts I)) := by
  have hc := hl.cellDefs
  have hb := hc.core.base
  have hcl : cellsIn (.q l.toArray) = l := by simp [cellsIn]
  have hD := Den_defs (reg := reg) (D := .q l.toArray) (by rw [hcl]; exact hl.noDefs) (popObj I).toV
  rw [show defsAt (.q l.toArray) = defsOf l by simp [defsAt, hcl]] at hD
  have hs : Den (defsOf l) (withDefs (.q l.toArray) reg)
      (form "COMP" [.s "cell:fetch", form "CONS" [form "CONST" [.s "FACTTYPES"], .s "DEFS"]]) (popObj I).toV =
        some (sigV fts) := by
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons (withDefs (.q l.toArray) reg) hb]
    simp [Den_const (withDefs (.q l.toArray) reg) hb, hD, Den_fetch hc, hl.sig]
  rw [checkV, Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons (withDefs (.q l.toArray) reg) hb]
  simp only [List.mapM_cons, List.mapM_nil, hs, Den_id (withDefs (.q l.toArray) reg) hb, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [show ([sigV fts, (popObj I).toV] : List V).toArray = #[sigV fts, (popObj I).toV] from rfl, popObj_toV,
    Den_typedAll hc]

/-- Create at FILE answers create's verdict and the state with FILE holding what create commits. -/
theorem Den_main (reg : Reg) {S : CSchema} (hS : WF S) {fts : List FactType} {l : List V} (hl : Runs S fts l)
    {P I : List Fact} (hP : fetch "FILE" l = some (popObj P).toV) (h : PosOn S.mcPos (P ++ I))
    (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I)))) (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    Den (defsOf l) (withDefs (.q l.toArray) reg) (mainV S) (popObj I).toV =
      some (.q #[(verdictOf S P I).toV, .q (store "FILE" (popObj (committedOf S P I)).toV l).toArray]) := by
  have hc := hl.cellDefs
  have hb := hc.core.base
  have hcl : cellsIn (.q l.toArray) = l := by simp [cellsIn]
  have hdefs : defsAt (.q l.toArray) = defsOf l := by simp [defsAt, hcl]
  rw [mainV, Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind]
  have hx : Den (defsOf l) (withDefs (.q l.toArray) reg) (form "CONS" [.s "id", .s "DEFS"]) (popObj I).toV =
      some (.q #[(popObj I).toV, .q l.toArray]) := by
    have hD := Den_defs (reg := reg) (D := .q l.toArray) (by rw [hcl]; exact hl.noDefs) (popObj I).toV
    rw [hdefs] at hD
    rw [Den_cons (withDefs (.q l.toArray) reg) hb]
    simp [Den_id (withDefs (.q l.toArray) reg) hb, hD]
  have hF : Den (defsOf l) (withDefs (.q l.toArray) reg)
      (form "COMP" [.s "cell:fetch", form "CONS" [form "CONST" [.s "FILE"], .n 2]])
      (.q #[(popObj I).toV, .q l.toArray]) = some (popObj P).toV := by
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons (withDefs (.q l.toArray) reg) hb]
    simp [Den_const (withDefs (.q l.toArray) reg) hb, Den_sel2, Den_fetch hc, hP]
  have hW : Den (defsOf l) (withDefs (.q l.toArray) reg) (createWV S) (.q #[(popObj P).toV, (popObj I).toV]) =
      some (createWSpec S P I).toV :=
    createW_mu hc.core (dedupSpec hl.dedupDefs) S hS P I h hR hA
  have hmid : Den (defsOf l) (withDefs (.q l.toArray) reg) (form "CONS" [form "COMP" [createWV S,
      form "CONS" [form "COMP" [.s "cell:fetch", form "CONS" [form "CONST" [.s "FILE"], .n 2]], .n 1]], .n 2])
      (.q #[(popObj I).toV, .q l.toArray]) = some (.q #[(createWSpec S P I).toV, .q l.toArray]) := by
    rw [Den_cons (withDefs (.q l.toArray) reg) hb]
    simp only [List.mapM_cons, List.mapM_nil, Den_sel2]
    rw [Den_comp _ _ hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons (withDefs (.q l.toArray) reg) hb]
    simp [hF, Den_sel1, hW]
  have hout : Den (defsOf l) (withDefs (.q l.toArray) reg) (form "CONS" [form "COMP" [.n 2, .n 1],
      form "COMP" [.s "cell:store", form "CONS" [form "CONST" [.s "FILE"], form "COMP" [.n 1, .n 1], .n 2]]])
      (.q #[(createWSpec S P I).toV, .q l.toArray]) =
      some (.q #[(verdictOf S P I).toV, .q (store "FILE" (popObj (committedOf S P I)).toV l).toArray]) := by
    have h11 : ∀ a b c : V, Den (defsOf l) (withDefs (.q l.toArray) reg) (form "COMP" [.n 1, .n 1])
        (.q #[.q #[a, b], c]) = some a := fun a b c => by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_sel1]
    have h21 : ∀ a b c : V, Den (defsOf l) (withDefs (.q l.toArray) reg) (form "COMP" [.n 2, .n 1])
        (.q #[.q #[a, b], c]) = some b := fun a b c => by
      rw [Den_comp _ _ hb.comp]
      simp [compL, Den_sel1, Den_sel2]
    have hst : ∀ a b : V, Den (defsOf l) (withDefs (.q l.toArray) reg)
        (form "COMP" [.s "cell:store", form "CONS" [form "CONST" [.s "FILE"], form "COMP" [.n 1, .n 1], .n 2]])
        (.q #[.q #[a, b], .q l.toArray]) = some (.q (store "FILE" a l).toArray) := fun a b => by
      rw [Den_comp _ _ hb.comp]
      simp only [compL, Option.bind_eq_bind, Option.bind_some]
      rw [Den_cons (withDefs (.q l.toArray) reg) hb]
      simp [Den_const (withDefs (.q l.toArray) reg) hb, h11, Den_sel2, Den_store hc]
    rw [createWSpec_eq, Den_cons (withDefs (.q l.toArray) reg) hb]
    simp [Obj.toV, Obj.toVL, h21, hst]
  simp [hx, hmid, hout]

/-- **Definition 1, the app as an AST system.** At a state whose cells run the app of schema S over the fact types fts
(Runs), FILE holding a population P typed on them, an input I typed on them is a transition (14.3.1): the mu's meaning
of SYSTEM:I under the state is the pair of create's verdict and the state with FILE holding the population create
commits, ↓FILE, where fts declares a role at each position the schema's mandatory constraints read (Covers) and the
population and the input close to a population that VerdictsFit holds of and each aggregate's fold answers, as Theorem 1
asks. The next state runs the app again (Runs.store), FILE typed where the schema's rules and aggregates derive facts of
each fact type's arity (committedOf_typed), so every later typed input is such a transition. -/
theorem app_step (reg : Reg) {S : CSchema} (hS : WF S) {fts : List FactType} {l : List V} (hl : Runs S fts l)
    {P I : List Fact} (hP : fetch "FILE" l = some (popObj P).toV) (hc : Covers fts S.mcPos) (hPt : TypedOn fts P)
    (hIt : TypedOn fts I) (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I))))
    (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    step reg (.q l.toArray) (popObj I).toV =
      ((verdictOf S P I).toV, .q (store "FILE" (popObj (committedOf S P I)).toV l).toArray) := by
  have hb := hl.cellDefs.core.base
  have hcl : cellsIn (.q l.toArray) = l := by simp [cellsIn]
  rw [step_input (resetOf?_popObj I)]
  apply transit_pair
  unfold sysAt
  have hsys : (defsAt (.q l.toArray))["SYSTEM"]? = some (systemV S) := by rw [defsAt_get, hcl, hl.sys]
  rw [Den_def _ _ hsys, show defsAt (.q l.toArray) = defsOf l by simp [defsAt, hcl], systemV, Den_cond _ _ hb.cond,
    Den_check reg hl]
  simp only [(typedB_iff fts I).mpr hIt, Option.bind_eq_bind, Option.bind_some, isT_tv, ite_true]
  exact Den_main reg hS hl hP (typedOn_posOn hc (typedOn_append hPt hIt)) hR hA

/-- An input not typed on the state's fact types is refused: the output is the error and the state is as it was. -/
theorem app_refuse (reg : Reg) {S : CSchema} {fts : List FactType} {l : List V} (hl : Runs S fts l) {I : List Fact}
    (hIt : typedB fts I = false) : step reg (.q l.toArray) (popObj I).toV = (errorOut, .q l.toArray) := by
  have hb := hl.cellDefs.core.base
  have hcl : cellsIn (.q l.toArray) = l := by simp [cellsIn]
  rw [step_input (resetOf?_popObj I)]
  apply transit_error
  unfold sysAt
  have hsys : (defsAt (.q l.toArray))["SYSTEM"]? = some (systemV S) := by rw [defsAt_get, hcl, hl.sys]
  rw [Den_def _ _ hsys, show defsAt (.q l.toArray) = defsOf l by simp [defsAt, hcl], systemV, Den_cond _ _ hb.cond,
    Den_check reg hl]
  simp [hIt, isT_tv, Den_const (withDefs (.q l.toArray) reg) hb, pairOf?, Mu.F]

/-! ## Startup (14.3.2) -/

/-- The state after RESETs of the cells cs, in order. -/
noncomputable def load (reg : Reg) (D : V) : List V → V
  | [] => D
  | c :: cs => load reg (step reg D (.q #[.s "RESET", c])).2 cs

/-- From a state SYSTEM is not defined in, RESETs of cells none of which is named SYSTEM put each first in turn, so the
state holds them last loaded first, ahead of what it held (14.3.2 (b)). -/
theorem load_cells (reg : Reg) : ∀ (cs : List V) (a : Array V), fetch "SYSTEM" cs = none →
    fetch "SYSTEM" a.toList = none → load reg (.q a) cs = .q (cs.reverse.toArray ++ a)
  | [], a, _, _ => by simp [load]
  | c :: cs, a, hc, ha => by
    have hsys : sysDefined (.q a) = false := by simp [sysDefined, cellsIn, ha]
    have hc' := fetch_eq_none.mp hc
    simp only [load, step_reset_undefined hsys]
    rw [load_cells reg cs (#[c] ++ a) (fetch_eq_none.mpr fun d hd => hc' d (List.mem_cons_of_mem _ hd))
      (by rw [fetch_eq_none]; intro d hd; simp only [Array.toList_append, List.mem_append] at hd
          rcases hd with hd | hd
          · simp at hd; subst hd; exact hc' _ List.mem_cons_self
          · exact fetch_eq_none.mp ha d hd)]
    simp

theorem fetch_reverse_none {n : String} {l : List V} (h : fetch n l = none) : fetch n l.reverse = none :=
  fetch_eq_none.mpr fun d hd => fetch_eq_none.mp h d (List.mem_reverse.mp hd)

/-- The cells an app boots from, in the order RESET loads them: the core's table and the definitions, each last first,
FACTTYPES holding the fact types, FILE holding the population P, and SYSTEM last, as a RESET after SYSTEM is defined is
taken as an input. -/
def bootCells (S : CSchema) (fts : List FactType) (P : List Fact) : List V :=
  (tableCells coreTable).reverse ++ defCells.reverse ++
    [cell "FACTTYPES" (sigV fts), cell "FILE" (popObj P).toV, cell "SYSTEM" (systemV S)]

/-- The cells of the booted app: SYSTEM, FILE, FACTTYPES, the definitions and the core's table. -/
def appCells (S : CSchema) (fts : List FactType) (P : List Fact) : List V :=
  cell "SYSTEM" (systemV S) :: cell "FILE" (popObj P).toV :: cell "FACTTYPES" (sigV fts) :: defCells ++
    tableCells coreTable

theorem appCells_runs (S : CSchema) (fts : List FactType) (P : List Fact) : Runs S fts (appCells S fts P) where
  core k hk := by
    have hpre : fetch k (cell "SYSTEM" (systemV S) :: cell "FILE" (popObj P).toV :: cell "FACTTYPES" (sigV fts) ::
        defCells) = none := by
      rw [fetch_eq_none]
      intro d hd
      simp only [defCells, accessCells, typeCells, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [isNamed, cellOf?_cell, beq_eq_false_iff_ne] <;> (rintro rfl; exact hk (by decide))
    rw [show appCells S fts P = (cell "SYSTEM" (systemV S) :: cell "FILE" (popObj P).toV ::
      cell "FACTTYPES" (sigV fts) :: defCells) ++ tableCells coreTable from rfl, fetch_append, hpre, fetch_tableCells]
    rfl
  sys := by simp [appCells, fetch, cellOf?_cell]
  sig := by simp [appCells, fetch, cellOf?_cell]
  named := by simp [appCells, defCells, accessCells, fetch, cellOf?_cell]
  fetchc := by simp [appCells, defCells, accessCells, fetch, cellOf?_cell]
  popc := by simp [appCells, defCells, accessCells, fetch, cellOf?_cell]
  storec := by simp [appCells, defCells, accessCells, fetch, cellOf?_cell]
  typedFact := by simp [appCells, defCells, accessCells, typeCells, fetch, cellOf?_cell]
  typedAll := by simp [appCells, defCells, accessCells, typeCells, fetch, cellOf?_cell]

theorem appCells_file (S : CSchema) (fts : List FactType) (P : List Fact) :
    fetch "FILE" (appCells S fts P) = some (popObj P).toV := by
  simp [appCells, fetch, cellOf?_cell]

/-- **Startup.** From the empty state, RESETs of the boot cells leave the app's state: SYSTEM is defined last, by
<RESET, <CELL, SYSTEM, s>>, and the cells ahead of it in the list, the fact types among them, are loaded as 14.3.2 (b)
says. -/
theorem app_boot (reg : Reg) (S : CSchema) (fts : List FactType) (P : List Fact) :
    load reg (.q #[]) (bootCells S fts P) = .q (appCells S fts P).toArray := by
  have hs : fetch "SYSTEM" (tableCells coreTable).reverse = none := by
    apply fetch_reverse_none
    rw [fetch_tableCells]; exact coreTable_appNames _ (by decide)
  have hd : fetch "SYSTEM" defCells.reverse = none := by
    apply fetch_reverse_none
    simp [defCells, accessCells, typeCells, fetch, cellOf?_cell]
  have hpre : fetch "SYSTEM" ((tableCells coreTable).reverse ++ defCells.reverse ++
      [cell "FACTTYPES" (sigV fts), cell "FILE" (popObj P).toV]) = none := by
    rw [fetch_append, fetch_append, hs, hd]
    simp [fetch, cellOf?_cell]
  have hsplit : ∀ (l : List V) (c : V) (D : V), load reg D (l ++ [c]) = load reg (load reg D l) [c] := by
    intro l c D
    induction l generalizing D with
    | nil => rfl
    | cons d ds ih => exact ih _
  have hb : bootCells S fts P = ((tableCells coreTable).reverse ++ defCells.reverse ++
      [cell "FACTTYPES" (sigV fts), cell "FILE" (popObj P).toV]) ++ [cell "SYSTEM" (systemV S)] := by
    simp [bootCells]
  rw [hb, hsplit, load_cells reg _ #[] hpre rfl]
  have hsys : sysDefined (.q (((tableCells coreTable).reverse ++ defCells.reverse ++
      [cell "FACTTYPES" (sigV fts), cell "FILE" (popObj P).toV]).reverse.toArray ++ #[])) = false := by
    simp only [sysDefined, cellsIn, Array.append_empty, List.toList_toArray, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
    exact fetch_reverse_none hpre
  simp only [load, step_reset_undefined hsys]
  simp [appCells, List.reverse_append]

/-! ## A tenant with DEFS of its own (Proposition 4) -/

/-- A tenant's step: the cell t of the state D holds the tenant's own state, a whole AST state with its own definitions
and SYSTEM, and an input to the tenant is a step of that state alone, its next state stored at t. A cell named t that D
does not hold is the error case, D as it was. -/
noncomputable def tenantStep (reg : Reg) (t : String) (D : List V) (x : V) : V × List V :=
  match fetch t D with
  | some Dt => ((step reg Dt x).1, store t (step reg Dt x).2 D)
  | none => (errorOut, D)

/-- Every cell but the tenant's is as it was. -/
theorem tenantStep_others (reg : Reg) {t k : String} (h : k ≠ t) (D : List V) (x : V) :
    fetch k (tenantStep reg t D x).2 = fetch k D := by
  unfold tenantStep
  split
  · exact fetch_store_ne h _ _
  · rfl

/-- The tenant's cell holds its state's next, and the output is its step's. -/
theorem tenantStep_own (reg : Reg) {t : String} {D : List V} {Dt : V} (h : fetch t D = some Dt) (x : V) :
    tenantStep reg t D x = ((step reg Dt x).1, store t (step reg Dt x).2 D) := by
  simp [tenantStep, h]

/-- What a tenant's step outputs and stores at t depends on the tenant's own state alone. -/
theorem tenantStep_local (reg : Reg) {t : String} {D D' : List V} (h : fetch t D = fetch t D') (x : V) :
    (tenantStep reg t D x).1 = (tenantStep reg t D' x).1 ∧
      fetch t (tenantStep reg t D x).2 = fetch t (tenantStep reg t D' x).2 := by
  unfold tenantStep
  rw [← h]
  split
  · simp [fetch_store]
  · exact ⟨rfl, h⟩

/-- A tenant whose state runs an app of its own, schema S over the fact types fts and FILE holding P typed on them: its
typed input I is that app's create, and the tenant's state runs the app again. -/
theorem tenantStep_app (reg : Reg) {S : CSchema} (hS : WF S) {fts : List FactType} {t : String} {D lt : List V}
    {P I : List Fact} (hD : fetch t D = some (.q lt.toArray)) (hl : Runs S fts lt)
    (hP : fetch "FILE" lt = some (popObj P).toV) (hc : Covers fts S.mcPos) (hPt : TypedOn fts P)
    (hIt : TypedOn fts I) (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I))))
    (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    tenantStep reg t D (popObj I).toV = ((verdictOf S P I).toV,
      store t (.q (store "FILE" (popObj (committedOf S P I)).toV lt).toArray) D) ∧
      Runs S fts (store "FILE" (popObj (committedOf S P I)).toV lt) := by
  rw [tenantStep_own reg hD, app_step reg hS hl hP hc hPt hIt hR hA]
  exact ⟨rfl, hl.store _⟩

/-! ## An extension's state (Corollary 6) -/

/-- An extension's step on the state: SYSTEM holding the extended schema's program, and FACTTYPES its fact types. -/
def extendCells (S : CSchema) (fts : List FactType) (l : List V) : List V :=
  store "FACTTYPES" (sigV fts) (store "SYSTEM" (systemV S) l)

/-- An extension of the app's schema to S' over the fact types fts' changes two cells of the state, SYSTEM's, which it
stores with S''s system program, a definition, and FACTTYPES', the schema's fact types: every other cell, FILE and every
other definition, is as it was, and the state runs the extended app. -/
theorem extend_runs {S S' : CSchema} {fts fts' : List FactType} {l : List V} (hl : Runs S fts l) :
    Runs S' fts' (extendCells S' fts' l) ∧
      ∀ k, k ≠ "SYSTEM" → k ≠ "FACTTYPES" → fetch k (extendCells S' fts' l) = fetch k l := by
  have ho : ∀ k, k ≠ "SYSTEM" → k ≠ "FACTTYPES" → fetch k (extendCells S' fts' l) = fetch k l := fun k h1 h2 => by
    rw [extendCells, fetch_store_ne h2, fetch_store_ne h1]
  refine ⟨⟨fun k hk => ?_, ?_, fetch_store _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ho⟩
  · rw [ho k (by rintro rfl; exact hk (by decide)) (by rintro rfl; exact hk (by decide)), hl.core k hk]
  · rw [extendCells, fetch_store_ne (by decide), fetch_store]
  · rw [ho _ (by decide) (by decide), hl.named]
  · rw [ho _ (by decide) (by decide), hl.fetchc]
  · rw [ho _ (by decide) (by decide), hl.popc]
  · rw [ho _ (by decide) (by decide), hl.storec]
  · rw [ho _ (by decide) (by decide), hl.typedFact]
  · rw [ho _ (by decide) (by decide), hl.typedAll]

end AST
end Core
