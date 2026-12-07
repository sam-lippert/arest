import LambdaHost.Core.Grant
import LambdaHost.Admissibility
/-
THE CONTROLS AN APP GENERATES ARE READ OFF THE FACTS IT COMMITS. Theorem 2 (LambdaHost.Admissibility) is stated over an
abstract schema and population: the transitions, which entities the population holds, each one's status, and the
grants. Here each is read off the population the app commits (the root's M). The transitions, the entities and their
statuses come through the four binary fact types the schema gives its state machine (Machine: for an app compiled
from readings, the names Core.ftKey gives the declared readings): a transition is a fact of `from` (transition,
source), with its event from `event` (transition, event type), as `Transition is triggered by Event Type` gives it,
and its target from `to` (transition, target); an entity's status is its fact of `status` (entity, status), and the
entities held are those with a status.

A transition's label is its event, not the transition's id, since the event is the operation the engine asks of both
the transition's link and the write that fires it (auth:op_of_link, auth:op_of_write): a link ⟨source, event, target⟩
names its event, and a write of the event's fact type names the event (case:a-write-of-an-event-names-the-event). So
Theorem 2's links are the events the engine offers, each authorized by a grant of that event.

The grants are those of Core.Grant, read off M as the representation's links read them, so an app has one notion of
grant: a fact ⟨caller, operation⟩ of the fact type M designates by its fact of `App answers authorization with Fact
Type`. Reading and firing are told apart by kind, not by a name: a link's operation is always an event, so a grant
authorizes a firing only where its operation is an event M holds, and a grant ⟨caller, readOp⟩ authorizes none unless
the schema names an event readOp (labels_not_readOp). The empty caller holds no grant, as the engine's gate refuses
it. Theorem 2's "S declares no user" is free here (app_controls); the engine reads it as whether M holds a designation,
since an app that designates no authorization fact type permits every operation to every caller (auth:default_policy),
and app_controls_engine is that reading. The engine reads the first designation fact and every one is read here; the
two agree where M holds at most one, which app_controls_engine assumes.

The controls a caller is shown are its links where it may read M, and none where it may not, as the engine's
navigation answers a refused caller before any control (controls). Since they read M, they are exactly the commands
that fire on the next create over M by a caller who may read. The engine gates a write over the population before the
input, so an input grants its own caller a transition only where the app is open; createF models no write gate, so
here what the input asserts counts once committed. Where no rule derives a grant (Core.GrantsAsserted), M's grants are
those of the population and the input. Only binary designations are modelled; unary and ternary ones are out of
scope.

Theorem 2 reads status as a function, and the reading here takes an entity's first status fact, and a transition's
first event and target facts. Each is the only one exactly where the app holds the uniqueness of that role ("Each
instance is in at most one Status", "Each Transition is triggered by at most one Event Type", "Each transition is to at
most one Status"): where the schema has all three and the app commits, every status fact of an entity is what the
reading answers, and every transition with a source, an event and a target is read whole. A transition with no event
or no target is no transition.
-/
namespace Core
open Mu Algebra

/-- The fact types a schema gives its state machine. -/
structure Machine where
  «from» : String
  event : String
  to : String
  status : String

/-- The second value of the first fact of a fact type that leads with x. -/
def second (P : List Fact) (ft x : String) : Option String :=
  ((ofType P ft).find? (·.head? == some x)).bind (·[1]?)

/-- The transitions the population holds: each from its source, labelled by its event, to its target. -/
def admSchema (N : Machine) (declaresUser : Bool) (M : List Fact) : Admissibility.Schema where
  transitions := (ofType M N.from).filterMap fun r =>
    match r with
    | [t, s] => (second M N.event t).bind fun ev => (second M N.to t).map fun s' => ⟨ev, s, s'⟩
    | _ => none
  declaresUser := declaresUser

/-- The grants M holds: each ⟨caller, operation⟩ of a designated fact type, but none of the empty caller. -/
def fireGrants (M : List Fact) : List (String × String) :=
  (grantRows M).filterMap fun r =>
    match r with
    | [c, l] => if c = "" then none else some (c, l)
    | _ => none

/-- The entities with a status in M, each one's status, and the grants M holds. -/
def admPop (N : Machine) (M : List Fact) : Admissibility.Population where
  holds := ((ofType M N.status).filterMap (·.head?)).eraseDups
  status e := second M N.status e
  grants := fireGrants M

/-- The controls a caller is shown for an entity: its links where it may read M, none where it may not. -/
def controls (N : Machine) (du : Bool) (M : List Fact) (c e : String) : List String :=
  if mayRead c M then Admissibility.links (admSchema N du M) (admPop N M) c e else []

/-- No grant is of the empty caller. -/
theorem fireGrants_tagged (M : List Fact) (c l : String) (h : (c, l) ∈ fireGrants M) : c ≠ "" := by
  simp only [fireGrants, List.mem_filterMap] at h
  obtain ⟨r, _, hr⟩ := h
  match r, hr with
  | [c', l'], hr =>
    by_cases hx : c' = ""
    · simp [hx] at hr
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact hx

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

/-- What the reading answers is a fact of the fact type. -/
theorem mem_of_second {P : List Fact} {ft x y : String} (hb : Binary P ft) (h : second P ft x = some y) :
    [x, y] ∈ ofType P ft := by
  unfold second at h
  cases hf : (ofType P ft).find? (·.head? == some x) with
  | none => simp [hf] at h
  | some r =>
    rw [hf] at h
    have hrm := List.mem_of_find?_eq_some hf
    have hrh := List.find?_some hf
    match r, hb r hrm, hrh, h, hrm with
    | [a, b], _, hrh, h, hrm =>
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hrh
      simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst hrh; subst h
      exact hrm

theorem mem_ofType_of {P : List Fact} {ft : String} {x : List String} (h : (ft, x) ∈ P) : x ∈ ofType P ft := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem uc_of_valid {S : CSchema} {M : List Fact} {ft : String} (hv : validSpec S M = true) (h : (ft, [0]) ∈ S.ucs) :
    (ucSpec M ft [0]).isEmpty = true := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1 _ h

/-- Every label a transition has is an event M holds for it. -/
theorem label_is_event (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event)
    (t : Admissibility.Transition) (ht : t ∈ (admSchema N du M).transitions) :
    ∃ x, [x, t.label] ∈ ofType M N.event := by
  simp only [admSchema, List.mem_filterMap] at ht
  obtain ⟨r, _, hr⟩ := ht
  match r, hr with
  | [x, s], hr =>
    cases he : second M N.event x with
    | none => simp [he] at hr
    | some ev =>
      cases hto : second M N.to x with
      | none => simp [he, hto] at hr
      | some s' =>
        simp only [he, hto, Option.bind_some, Option.map_some, Option.some.injEq] at hr
        subst hr
        exact ⟨x, mem_of_second hb he⟩

/-- Every link is an event M holds for a transition; and where no event is named readOp, none is readOp, so a grant
of reading authorizes no firing. -/
theorem labels_events (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event) (c e l : String)
    (hl : l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e) :
    (∃ x, [x, l] ∈ ofType M N.event) ∧ ((∀ x, [x, readOp] ∉ ofType M N.event) → l ≠ readOp) := by
  obtain ⟨_, t, ht, htl, _, _⟩ := (Admissibility.links_iff_adm _ _ c e l).mp hl
  obtain ⟨x, hx⟩ := label_is_event N du M hb t ht
  rw [htl] at hx
  refine ⟨⟨x, hx⟩, fun hn hr => ?_⟩
  subst hr
  exact hn x hx

theorem controls_iff_adm (N : Machine) (du : Bool) (M : List Fact) (c e l : String) :
    l ∈ controls N du M c e ↔
      mayRead c M = true ∧ Admissibility.Adm (admSchema N du M) (admPop N M) e c l := by
  unfold controls
  by_cases h : mayRead c M = true
  · simp only [h, ↓reduceIte, true_and]; exact Admissibility.links_iff_adm _ _ c e l
  · simp [h]

theorem controls_iff_fires (N : Machine) (du : Bool) (M : List Fact) (c e l : String) :
    l ∈ controls N du M c e ↔
      mayRead c M = true ∧ (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true := by
  unfold controls
  by_cases h : mayRead c M = true
  · simp only [h, ↓reduceIte, true_and]; exact Admissibility.links_iff_fires _ _ c e l
  · simp [h]

/-- The app's controls, for any choice of whether the app declares a user. Read off the population M the app commits
for an accepted schema, where it holds the uniqueness of an instance's status, of a transition's event and of its
target: each status fact is the entity's status; each transition with a source, an event and a target is read whole,
labelled by its event; every link is an event M holds, and none is readOp where no event is named so; no grant is of
the empty caller; where no rule derives a grant M's grants are those of the population and the input; and the
controls for an entity and a caller are exactly the operationally admissible labels (Theorem 2) where the caller may
read M, and exactly the commands that commit and fire when it enters them on M; a caller who may not read has none. -/
theorem app_controls (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (N : Machine)
    (hst : (N.status, [0]) ∈ S.ucs) (hev : (N.event, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) (du : Bool) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
      (∀ t ev s s', (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M → (N.to, [t, s']) ∈ M →
        (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        (∃ x, (N.event, [x, l]) ∈ M) ∧ ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
      (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e, mayRead c M = false → controls N du M c e = []) ∧
      (∀ c e l, l ∈ controls N du M c e ↔
        mayRead c M = true ∧ Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ controls N du M c e ↔
        mayRead c M = true ∧ (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) := by
  intro M hv
  have hroot := app_from_facts_least reg Q S hQ n P I h
  have hbin := iter_allBin S.rules n _ h
  have hbe := allBin_binary M hbin N.event
  refine ⟨?_, fun e s hes => ?_, fun t ev s s' hf he ht => ?_, fun c e l hl => ?_,
    fun c l hcl => fireGrants_tagged M c l hcl, fun hg => ?_, fun c e hr => by simp [controls, hr],
    fun c e l => controls_iff_adm N du M c e l, fun c e l => controls_iff_fires N du M c e l⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · exact second_of_uc (uc_of_valid hv hst) (allBin_binary M hbin _) (mem_ofType_of hes)
  · simp only [admSchema, List.mem_filterMap]
    refine ⟨[t, s], mem_ofType_of hf, ?_⟩
    simp [second_of_uc (uc_of_valid hv hev) hbe (mem_ofType_of he),
      second_of_uc (uc_of_valid hv hto) (allBin_binary M hbin _) (mem_ofType_of ht)]
  · obtain ⟨⟨x, hx⟩, hn⟩ := labels_events N du M hbe c e l hl
    refine ⟨⟨x, ?_⟩, fun hno => hn fun y hy => hno y ?_⟩
    · simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at hx
      obtain ⟨f, ⟨hf, hft⟩, hfx⟩ := hx
      rw [← hft, ← hfx]; exact hf
    · simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at hy
      obtain ⟨f, ⟨hf, hft⟩, hfx⟩ := hy
      rw [← hft, ← hfx]; exact hf
  · simp only [admPop, fireGrants]
    rw [(grantRows_iter _ _ hg n).2]

/-- The app's controls as the engine reads them: the app declares a user exactly where M holds a designation, and M
holds at most one, so who may read and the grants are those of its first designation fact, as the engine reads them. -/
theorem app_controls_engine (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (N : Machine)
    (hst : (N.status, [0]) ∈ S.ucs) (hev : (N.event, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) :
    let M := iterSpec S.rules n (P ++ I)
    let du := !(designRows M).isEmpty
    validSpec S M = true → (designRows M).length ≤ 1 →
      (∀ c, mayRead c M = mayReadFirst c M) ∧ grantRows M = grantRowsFirst M ∧
      (∀ c e, mayRead c M = false → controls N du M c e = []) ∧
      (∀ c e l, l ∈ controls N du M c e ↔
        mayRead c M = true ∧ Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ controls N du M c e ↔
        mayRead c M = true ∧ (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) := by
  intro M du hv h1
  have hc := app_controls reg Q S hQ n P I h N hst hev hto du hv
  exact ⟨fun c => mayRead_first c M h1, grantRows_first M h1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2⟩

/-- The notes store of fixture:gate-ops-store, with a note in the transition's source status: the app designates
`User may Operation`, sal may `Note has Stamp`, and t1, triggered by `Note has Stamp`, goes from Draft to Stamped. -/
def gateOps : List Fact :=
  [("AppAnswersAuthorizationWithFactType", ["probe-app", "UserMayOperation"]),
   ("UserMayOperation", ["sal", "Note has Stamp"]),
   ("TransitionIsFromStatus", ["t1", "Draft"]),
   ("TransitionIsTriggeredByEventType", ["t1", "Note has Stamp"]),
   ("TransitionIsToStatus", ["t1", "Stamped"]),
   ("NoteIsInStatus", ["n1", "Draft"])]

def gateOpsMachine : Machine :=
  { «from» := "TransitionIsFromStatus", event := "TransitionIsTriggeredByEventType", to := "TransitionIsToStatus",
    status := "NoteIsInStatus" }

/-- Over the fixture, the transition is offered to sal by its event, the operation the grant names, and to no one
else; and sal, holding no grant of reading, is shown no control, as the engine's navigation refuses it. -/
theorem gate_ops_store :
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n1" =
      ["Note has Stamp"] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n1" = [] ∧
    controls gateOpsMachine true gateOps "sal" "n1" = [] := by
  decide

end Core
