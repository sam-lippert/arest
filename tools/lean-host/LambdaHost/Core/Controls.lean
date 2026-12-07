import LambdaHost.Core.Root
import LambdaHost.Admissibility
/-
THE CONTROLS AN APP GENERATES ARE READ OFF THE FACTS IT COMMITS. Theorem 2 (LambdaHost.Admissibility) is stated over an
abstract schema and population: the transitions, which entities the population holds, each one's status, and the
grants. Here the transitions, the entities and their statuses are read off the population the app commits (the root's
M), through the three binary fact types the schema gives its state machine (Machine: for an app compiled from readings,
the names Core.ftKey gives the declared readings): a transition is a fact of `from` (transition, source) with its
target from `to` (transition, target), an entity's status its fact of `status` (entity, status), and the entities held
are those with a status. A grant is a fact ⟨caller, transition⟩ of the schema's own grant fact type, the one the
representation's links read (Core.Represent), so an app has one notion of grant, and a schema that names none grants
nothing. As there, grants are read from the population committed before the input, so no input grants itself a
transition, and no rule derives them, so the committed population holds exactly the grants of the population and the
input. Whether the schema declares a user is the schema's to say, so it is given.

Theorem 2 reads status as a function, and the reading here takes an entity's first status fact, and a transition's
first target fact. Each is the only one exactly where the app holds the uniqueness of that role ("Each instance is in at
most one Status", "Each transition is to at most one Status"): where the schema has both and the app commits, every
status fact of an entity is what the reading answers, and every transition with a source and a target is read whole
(app_controls). So the links the app emits for an entity and a caller, read off what it commits, are the operationally
admissible labels and exactly the commands that would fire. A transition with a source and no target is no transition.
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

/-- The facts of the grant fact type a schema names, where it names one; none otherwise. -/
def grantRows (gr : Option String) (G : List Fact) : List (List String) :=
  match gr with
  | some g => ofType G g
  | none => []

/-- The entities with a status in M and each one's status, and the grants G holds of the grant fact type gr. -/
def admPop (N : Machine) (gr : Option String) (M G : List Fact) : Admissibility.Population where
  holds := ((ofType M N.status).filterMap (·.head?)).eraseDups
  status e := second M N.status e
  grants := (grantRows gr G).filterMap fun r =>
    match r with
    | [c, l] => some (c, l)
    | _ => none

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

/-- The app's controls. Read off the population the app commits for an accepted schema, where it holds the uniqueness
of an instance's status and of a transition's target, with grants of the schema's grant fact type read from the
population before the input: each status fact is the entity's status, each transition with a source and a target
is read whole, the committed population's grants are those of the population and the input, and the links for an
entity and a caller are exactly the operationally admissible labels (Theorem 2) and exactly the commands that would
commit and fire. -/
theorem app_controls (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (N : Machine)
    (hst : (N.status, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) (du : Bool) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N S.grant M P).status e = some s) ∧
      (∀ t s s', (N.from, [t, s]) ∈ M → (N.to, [t, s']) ∈ M →
        (⟨t, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ g, S.grant = some g → ofType M g = ofType (P ++ I) g) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N S.grant M P) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N S.grant M P) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N S.grant M P) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N S.grant M P) ⟨l, e, c⟩).fires = true) := by
  intro M hv
  have hroot := app_from_facts_least reg Q S hQ n P I h
  have hbin := iter_allBin S.rules n _ h
  refine ⟨?_, fun e s hes => ?_, fun t s s' hf ht => ?_,
    fun g hg => ofType_iter_grant (readC?_sound hQ).2.2.2 hg n _, fun c e l => Admissibility.links_iff_adm _ _ c e l,
    fun c e l => Admissibility.links_iff_fires _ _ c e l⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · exact second_of_uc (uc_of_valid hv hst) (allBin_binary M hbin _) (mem_ofType_of hes)
  · simp only [admSchema, List.mem_filterMap]
    refine ⟨[t, s], mem_ofType_of hf, ?_⟩
    simp [second_of_uc (uc_of_valid hv hto) (allBin_binary M hbin _) (mem_ofType_of ht)]

end Core
