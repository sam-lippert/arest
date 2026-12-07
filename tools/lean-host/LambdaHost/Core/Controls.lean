import LambdaHost.Core.Grant
import LambdaHost.Admissibility
/-
THE CONTROLS AN APP GENERATES ARE READ OFF THE FACTS IT COMMITS. Theorem 2 (LambdaHost.Admissibility) is stated over an
abstract schema and population: the transitions, which entities the population holds, each one's status, and the
grants. Here each is read off the population the app commits (the root's M). The transitions, the entities and their
statuses come through the three binary fact types the schema gives its state machine (Machine: for an app compiled
from readings, the names Core.ftKey gives the declared readings): a transition is a fact of `from` (transition,
source) with its target from `to` (transition, target), an entity's status its fact of `status` (entity, status), and
the entities held are those with a status.

The grants are those of Core.Grant, read off M as the representation's links read them, so an app has one notion of
grant: a fact ⟨caller, operation⟩ of the fact type M designates by its fact of `App answers authorization with Fact
Type`. As in the engine, the operation that fires a transition is its label, its event, whose firing enters the
event's trigger fact, and that is the operation the engine asks of both the transition's link and the write that fires
it (auth:op_of_link, auth:op_of_write). Reading is the operation readOp, and a grant of it is a read, never a firing:
the controls take no grant of readOp, so a read grant and a transition label cannot be confused. The empty caller
holds no grant, as the engine's gate refuses it. Theorem 2's "S declares no user" is read as the engine reads it: an
app that designates no authorization fact type permits every operation to every caller (auth:default_policy), so the
app declares a user exactly where M holds a designation (app_controls); the lemma over any such choice is
app_controls_du, of which app_controls is the narrower reading. Since the controls read M, the links are exactly the
commands that fire on the next create over M, and an input can grant its own caller a transition, as the engine,
checking the committed population, lets it. Where no rule derives a grant (Core.GrantsAsserted), M's grants are those
of the population and the input. Only binary designations are modelled; unary and ternary ones are out of scope.

Theorem 2 reads status as a function, and the reading here takes an entity's first status fact, and a transition's
first target fact. Each is the only one exactly where the app holds the uniqueness of that role ("Each instance is in at
most one Status", "Each transition is to at most one Status"): where the schema has both and the app commits, every
status fact of an entity is what the reading answers, and every transition with a source and a target is read whole.
So the links the app emits for an entity and a caller, read off what it commits, are the operationally admissible
labels and exactly the commands that would fire. A transition with a source and no target is no transition.
-/
namespace Core
open Mu Algebra

/-- The fact types a schema gives its state machine. -/
structure Machine where
  «from» : String
  to : String
  status : String

/-- The second value of the first fact of a fact type that leads with x. -/
def second (P : List Fact) (ft x : String) : Option String :=
  ((ofType P ft).find? (·.head? == some x)).bind (·[1]?)

/-- The transitions the population holds: each from its source, to its target. -/
def admSchema (N : Machine) (declaresUser : Bool) (M : List Fact) : Admissibility.Schema where
  transitions := (ofType M N.from).filterMap fun r =>
    match r with
    | [t, s] => (second M N.to t).map fun s' => ⟨t, s, s'⟩
    | _ => none
  declaresUser := declaresUser

/-- The grants M holds for firing: each ⟨caller, operation⟩ of a designated fact type, but none of the empty caller
and none of the read operation. -/
def fireGrants (M : List Fact) : List (String × String) :=
  (grantRows M).filterMap fun r =>
    match r with
    | [c, l] => if c = "" ∨ l = readOp then none else some (c, l)
    | _ => none

/-- The entities with a status in M, each one's status, and the grants M holds for firing. -/
def admPop (N : Machine) (M : List Fact) : Admissibility.Population where
  holds := ((ofType M N.status).filterMap (·.head?)).eraseDups
  status e := second M N.status e
  grants := fireGrants M

/-- No grant for firing is of the empty caller or of the read operation. -/
theorem fireGrants_tagged (M : List Fact) (c l : String) (h : (c, l) ∈ fireGrants M) : c ≠ "" ∧ l ≠ readOp := by
  simp only [fireGrants, List.mem_filterMap] at h
  obtain ⟨r, _, hr⟩ := h
  match r, hr with
  | [c', l'], hr =>
    by_cases hx : c' = "" ∨ l' = readOp
    · simp [hx] at hr
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact not_or.mp hx

/-- Where no two facts of a binary fact type share a first value, the reading answers each fact's second. -/
theorem second_of_uc {P : List Fact} {ft x y : String} (hu : (ucSpec P ft [0]).isEmpty = true)
    (hb : Binary P ft) (hxy : [x, y] ∈ ofType P ft) : second P ft x = some y := by
  unfold second
  have hfind : ((ofType P ft).find? (·.head? == some x)).isSome := by
    rw [List.find?_isSome]; exact ⟨[x, y], hxy, by simp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfind
  have hrm := List.mem_of_find?_eq_some hr
  have hrh := List.find?_some hr
  have hlen := hb r hrm
  match r, hlen, hrh with
  | [x', y'], _, hrh =>
    simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hrh
    subst hrh
    by_cases hyy : y' = y
    · subst hyy; simp [hr]
    · exfalso
      have : ([x', y'], [x', y]) ∈ ucSpec P ft [0] := by
        simp only [ucSpec, List.mem_filter, List.mem_flatMap, List.mem_map]
        refine ⟨⟨[x', y'], hrm, [x', y], hxy, rfl⟩, ?_⟩
        simp [hyy]
      simp [List.isEmpty_iff] at hu
      rw [hu] at this
      simp at this

theorem mem_ofType_of {P : List Fact} {ft : String} {x : List String} (h : (ft, x) ∈ P) : x ∈ ofType P ft := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem uc_of_valid {S : CSchema} {M : List Fact} {ft : String} (hv : validSpec S M = true) (h : (ft, [0]) ∈ S.ucs) :
    (ucSpec M ft [0]).isEmpty = true := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1 _ h

/-- The app's controls, for any choice of whether the app declares a user. Read off the population M the app commits
for an accepted schema, where it holds the uniqueness of an instance's status and of a transition's target: each status
fact is the entity's status, each transition with a source and a target is read whole, no grant for firing is of the
empty caller or of the read operation, where no rule derives a grant M's grants for firing are those of the population
and the input, and the links for an entity and a caller are exactly the operationally admissible labels (Theorem 2)
and exactly the commands that commit and fire when entered on M. -/
theorem app_controls_du (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (N : Machine)
    (hst : (N.status, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) (du : Bool) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
      (∀ t s s', (N.from, [t, s]) ∈ M → (N.to, [t, s']) ∈ M →
        (⟨t, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "" ∧ l ≠ readOp) ∧
      (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) := by
  intro M hv
  have hroot := app_from_facts_least reg Q S hQ n P I h
  have hbin := iter_allBin S.rules n _ h
  refine ⟨?_, fun e s hes => ?_, fun t s s' hf ht => ?_, fun c l hcl => fireGrants_tagged M c l hcl,
    fun hg => ?_, fun c e l => Admissibility.links_iff_adm _ _ c e l,
    fun c e l => Admissibility.links_iff_fires _ _ c e l⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · exact second_of_uc (uc_of_valid hv hst) (allBin_binary M hbin _) (mem_ofType_of hes)
  · simp only [admSchema, List.mem_filterMap]
    refine ⟨[t, s], mem_ofType_of hf, ?_⟩
    simp [second_of_uc (uc_of_valid hv hto) (allBin_binary M hbin _) (mem_ofType_of ht)]
  · simp only [admPop, fireGrants]
    rw [(grantRows_iter _ _ hg n).2]

/-- The app's controls, the app declaring a user exactly where M holds a designation, as the engine reads it: the
narrower reading of app_controls_du, whose choice is free. -/
theorem app_controls (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (N : Machine)
    (hst : (N.status, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
      (∀ t s s', (N.from, [t, s]) ∈ M → (N.to, [t, s']) ∈ M →
        (⟨t, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N (!(designRows M).isEmpty) M).transitions) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "" ∧ l ≠ readOp) ∧
      (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N (!(designRows M).isEmpty) M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N (!(designRows M).isEmpty) M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N (!(designRows M).isEmpty) M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N (!(designRows M).isEmpty) M) (admPop N M) ⟨l, e, c⟩).fires = true) :=
  app_controls_du reg Q S hQ n P I h N hst hto (!(designRows (iterSpec S.rules n (P ++ I))).isEmpty)

end Core
