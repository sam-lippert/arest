import LambdaHost.Core.Grant
import LambdaHost.Core.KeyedRuns
import LambdaHost.Admissibility
/-
THE CONTROLS AN APP GENERATES ARE READ OFF THE FACTS IT COMMITS. Theorem 2 (LambdaHost.Admissibility) is stated over an
abstract schema and population: the transitions, which entities the population holds, each one's status, and the grants.
Here each is read off the population the app commits (M, what closing derives from the population and the input where it
validates: controls_mu, Core.TransitionControls), through the fact types the schema gives a state machine (Machine: for
an app compiled from readings, the names Core.ftKey gives the declared readings).

The machine is one machine, and it is the machine of the entities it reads, as ui:smd reads it: an entity is held
exactly where one of its types (`instOf`, ⟨entity, object type⟩, as Object Type Instance is instance of Object Type
gives it, an entity having any number) is one the machine is for (`forType`, ⟨machine, object type⟩, as State Machine
Definition is for Object Type gives it) (held_iff). The engine reads every type of the entity too, and picks the most
specific that has a machine (ui:mt_hits, ui:mt_pick); the subtype order it picks by is not modeled, so the two agree
where at most one of the entity's types has a machine (OneMachineType, ofMachine_one), which an app whose subtypes bear
no machine of their own meets. A transition is one defined in the machine (`defined`, ⟨transition, machine⟩, as
Transition is defined in State Machine Definition), with its source from `from` ⟨transition, source⟩, its event from
`event` ⟨transition, event type⟩, as Transition is triggered by Event Type gives it, and its target from `to`
⟨transition, target⟩. So the model covers the transition leg of the engine's links for an entity (main:links_for,
auth:links over main:links_at, its transitions main:trs_at) for a machine with no nesting, whose transitions are those
defined in it, as main:machine_direct reads them; the machines nested in one and the transitions a composite status
passes to the statuses within it (main:machine_trs) are out of scope, as is a type an entity has only by the subtype
cone (ui:machine_type reads the cone, the facts here only what is filed). The nav leg of those links is the
representation's (Core.linksSpec, gated by reading).

An entity's status is a fact, as the metamodel's two rules for Object Type Instance is currently in Status read it
(instances.md): the status M stores for it (`current`, ⟨entity, status⟩, as the stored rows of State Machine is
currently in Status give it, a machine read as the entity it is for, main:sm_id), and for an entity of a type the
machine is for that M stores none, the status the machine starts at (`initial`, ⟨status, machine⟩, as Status is initial
in State Machine Definition gives it). The metamodel gives that status where no State Machine is for the entity, and the
reading here where M stores none; the two agree wherever the entities a machine is for are those M stores a status for,
as the engine keeps them: a machine is asserted by the step that first moves its entity, beside the status that move
writes (store:step_mints, store:step_put). A served store answers the status so: main:sp3 reads the stored rows first,
and main:st_b3 gives an instance with none its machine's initial status. The engine starts a machine at the leaf a
composite initial status descends to (main:leaf_initial), and at a status rooted in the machine where none is initial;
neither is modeled, and neither is the fold by which a store that is not served answers an instance with no stored row
(main:status_folded).

A status moves by a write (moveSpec, the single move of Proposition 2).
This abstraction takes an admitted event and a functional destination.
The other entities retain their status (move_frame). writeMoves selects
each subject at the machine role and folds its input in order. It does
not discharge the guard premise for an arbitrary incoming event.

Core.Serve.Guard.Agreement carries the separate execution result for the
served machine. Its event filter reads Guard guards Transition and Guard
references Fact Type over a closed population, before projecting players.
A passage requires one such qualified event at the source reached by
the preceding steps. Permuting the rows preserves that judgment for a
fixed machine. The generated offer asks the same question on the players
bound by its route. This result concerns guard eligibility. Permissions,
performed predicates and parent-machine event propagation are separate.

A transition's label is its event, not the transition's id, since the event is the operation the engine asks of both
the transition's link and the write that fires it (auth:op_of_link, auth:op_of_write): a link ⟨source, event, target⟩
names its event, and a write of the event's fact type names the event (case:a-write-of-an-event-names-the-event). So
Theorem 2's links are the events the engine offers, each authorized by a grant of that event; the engine's case
case:a-transition-is-offered-by-its-event answers the links gate_ops_store states of its hand model.

The grants are those of Core.Grant, read off M as the representation's links read them, so an app has one notion of
grant: a fact ⟨caller, operation⟩ of the fact type M designates by its fact of `App answers authorization with Fact
Type`. Reading and firing are told apart by kind, not by a name: a link's operation is always an event M holds for a
transition of the machine, so a grant authorizes a firing only where its operation is such an event, and where M holds
no event named readOp, a grant ⟨caller, readOp⟩ authorizes none (labels_events). The empty caller holds no grant, as the
engine's gate refuses it. Theorem 2's "S declares no user" is free here (controls_mu holds for either); the engine reads
it as whether M holds a designation, since an app that designates no authorization fact type permits every operation to
every caller (auth:default_policy). The engine reads the first designation fact and every one is read here; the two
agree where every designation fact M holds designates what the first does (OneDesign), and the grants are the same list
where M holds at most one.

The links are not asked who may read: main:links_for offers a transition to a caller holding a grant of its event
whether or not it may read, as case:a-designation-of-operations-takes-the-operation-it-names commits its write. What a
screen offers a caller is those links where it may read and nothing where it may not (navigate): what fires, and only
for a caller the screen answers. The engine's screen builds its buttons apart from this (ui:transitions takes no caller
and offers every transition from the status, and the click is refused later); navigate is not a statement about those
buttons. Since the links read M, they are exactly the labels whose commands Admissibility's create, the command
semantics Theorem 2 is stated against, commits and fires over the machine read off M. That create is not the app's: the
app's create refuses an input that breaks a constraint, which a command does not ask, and it models no write gate, where
the engine gates a write over the population before the input, so an input grants its own caller a transition only where
the app is open; here what the input asserts counts once committed. Where no rule derives the designation fact type or a
fact type the population and the input designate (Core.GrantsAsserted), M's grants are theirs. Only binary designations
are modeled; unary and ternary ones are out of scope.

Theorem 2 reads status as a function, and the reading here takes an entity's first stored status, the first status M
holds initial in the machine, and a transition's first event and target facts. The metamodel declares each the only one:
each State Machine is currently in exactly one Status, for each State Machine Definition at most one Status is initial
in that State Machine Definition, each Transition is triggered by exactly one Event Type, and each Transition is to
exactly one Status. A first is the only one wherever the app holds that uniqueness. The hypotheses ask three of them of
the schema, and not the initial status's: the core compiles no sentence of the form the metamodel states it in
(Core.Readings), so the metamodel's sentence gives a compiled app no such uniqueness, and the statements read the status
a machine starts at as initialOf, a status M holds initial in the machine, and the one wherever M holds at most one
(initialOf_one). The uniquenesses are all the hypotheses carry, and the mandatory part of a role is not assumed. Where
the schema has the three and the app commits, an entity's status is the one M stores for it, or where M stores none and
the entity is of a type the machine is for, the status the machine starts at (status_iff); every transition of the
machine with a source, an event and a target is read whole, and a transition with no event or no target is no
transition.
-/
namespace Core
open Mu Algebra

/-- The machine, and the fact types a schema gives state machines and the types of their entities. -/
structure Machine where
  smd : String
  forType : String
  instOf : String
  defined : String
  «from» : String
  event : String
  to : String
  initial : String
  current : String

/-- The second value of the first fact of a fact type that leads with x. -/
def second (P : List Fact) (ft x : String) : Option String :=
  ((ofType P ft).find? (·.head? == some x)).bind (·[1]?)

/-- The transitions of the machine the population holds: each defined in it, from its source, labeled by its event,
to its target. -/
def admSchema (N : Machine) (declaresUser : Bool) (M : List Fact) : Admissibility.Schema where
  transitions := (ofType M N.from).filterMap fun r =>
    match r with
    | [t, s] =>
      if (ofType M N.defined).contains [t, N.smd] then
        (second M N.event t).bind fun ev => (second M N.to t).map fun s' => ⟨ev, s, s'⟩
      else none
    | _ => none
  declaresUser := declaresUser

/-- The status the machine starts at: the first status M holds initial in it. -/
def initialOf (N : Machine) (M : List Fact) : Option String :=
  (ofType M N.initial).findSome? fun r =>
    match r with
    | [s, m] => if m = N.smd then some s else none
    | _ => none

/-- The grants M holds: each ⟨caller, operation⟩ of a designated fact type, but none of the empty caller. -/
def fireGrants (M : List Fact) : List (String × String) :=
  (grantRows M).filterMap fun r =>
    match r with
    | [c, l] => if c = "" then none else some (c, l)
    | _ => none

/-- Whether the machine is for one of the entity's types: some type fact of the entity names a type it is for. -/
def ofMachine (N : Machine) (M : List Fact) (e : String) : Bool :=
  (ofType M N.instOf).any fun r => r.head? == some e && (ofType M N.forType).contains [N.smd, r.getD 1 ""]

/-- A type has a machine where some machine is for it. -/
def HasMachine (N : Machine) (M : List Fact) (ty : String) : Prop := ∃ m, [m, ty] ∈ ofType M N.forType

/-- At most one of the entity's types has a machine, so the type the engine picks for it is that one, whatever the
subtype order. -/
def OneMachineType (N : Machine) (M : List Fact) (e : String) : Prop :=
  ∀ ty1 ty2, [e, ty1] ∈ ofType M N.instOf → [e, ty2] ∈ ofType M N.instOf → HasMachine N M ty1 → HasMachine N M ty2 →
    ty1 = ty2

/-- The entities of the machine's types, each one's status, and the grants M holds. An entity's status is the one M
stores for it, and for an entity of a type the machine is for that M stores none, the status the machine starts at. -/
def admPop (N : Machine) (M : List Fact) : Admissibility.Population where
  holds := (((ofType M N.instOf).filterMap (·.head?)).eraseDups).filter (ofMachine N M)
  status e := (second M N.current e).or (if ofMachine N M e then initialOf N M else none)
  grants := fireGrants M

/-- What a screen offers a caller of an entity's controls: main:links_for's transition links where it may read M, none
where it may not. -/
def navigate (N : Machine) (du : Bool) (M : List Fact) (c e : String) : List String :=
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

/-- Where no fact of a binary fact type pairs x with a value, the reading answers nothing of x. -/
theorem second_none {P : List Fact} {ft x : String} (hb : Binary P ft) (h : ∀ y, [x, y] ∉ ofType P ft) :
    second P ft x = none := by
  unfold second
  cases hf : (ofType P ft).find? (·.head? == some x) with
  | none => rfl
  | some r =>
    exfalso
    have hrm := List.mem_of_find?_eq_some hf
    have hrh := List.find?_some hf
    match r, hb r hrm, hrh, hrm with
    | [a, b], _, hrh, hrm =>
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hrh
      subst hrh
      exact h b hrm

theorem mem_ofType_of {P : List Fact} {ft : String} {x : List String} (h : (ft, x) ∈ P) : x ∈ ofType P ft := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-- Two facts of a fact type that agree at a role a uniqueness spans alone are one fact. -/
theorem uc_unique {P : List Fact} {ft : String} {j : Nat} (hu : (ucSpec P ft [j]).isEmpty = true)
    {x y : List String} (hx : x ∈ ofType P ft) (hy : y ∈ ofType P ft) (hs : (x[j]?).isSome = true)
    (he : x[j]? = y[j]?) : x = y := by
  by_cases hne : x = y
  · exact hne
  · have : (x, y) ∈ ucSpec P ft [j] := by
      simp only [ucSpec, List.mem_filter, List.mem_flatMap, List.mem_map]
      refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
      simp [hne, hs, ← he]
    simp [List.isEmpty_iff] at hu
    rw [hu] at this
    simp at this

/-- Over a population that validates, a uniqueness the schema holds on one role is empty of violations. -/
theorem uc_of_valid_at {S : CSchema} {M : List Fact} {ft : String} {j : Nat} (hv : validSpec S M = true)
    (h : (ft, [j]) ∈ S.ucs) : (ucSpec M ft [j]).isEmpty = true := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1.1.1.1 _ h

theorem uc_of_valid {S : CSchema} {M : List Fact} {ft : String} (hv : validSpec S M = true) (h : (ft, [0]) ∈ S.ucs) :
    (ucSpec M ft [0]).isEmpty = true :=
  uc_of_valid_at hv h

/-- Retain the same transition identifier through the event and both endpoints. -/
theorem transition_facts (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event)
    (tr : Admissibility.Transition) (ht : tr ∈ (admSchema N du M).transitions) :
    ∃ x, [x, N.smd] ∈ ofType M N.defined ∧ [x, tr.label] ∈ ofType M N.event ∧
      [x, tr.source] ∈ ofType M N.from ∧ second M N.to x = some tr.target := by
  simp only [admSchema, List.mem_filterMap] at ht
  obtain ⟨r, hs, hr⟩ := ht
  match r, hr with
  | [x, s], hr =>
    by_cases hd : (ofType M N.defined).contains [x, N.smd] = true
    · simp only [hd, ↓reduceIte] at hr
      cases he : second M N.event x with
      | none => simp [he] at hr
      | some ev =>
        cases hto : second M N.to x with
        | none => simp [he, hto] at hr
        | some s' =>
          simp only [he, hto, Option.bind_some, Option.map_some, Option.some.injEq] at hr
          subst hr
          exact ⟨x, List.contains_iff_mem.mp hd, mem_of_second hb he, hs, hto⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hr

/-- Every transition read is defined in the machine, and its label is an event M holds for it. -/
theorem transition_of (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event)
    (tr : Admissibility.Transition) (ht : tr ∈ (admSchema N du M).transitions) :
    ∃ x, [x, N.smd] ∈ ofType M N.defined ∧ [x, tr.label] ∈ ofType M N.event := by
  obtain ⟨x, hd, he, _⟩ := transition_facts N du M hb tr ht
  exact ⟨x, hd, he⟩

/-- Every link is an event M holds for a transition of the machine; and where M holds no event named readOp, none is
readOp, so a grant of reading authorizes no firing. -/
theorem labels_events (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event) (c e l : String)
    (hl : l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e) :
    (∃ x, [x, N.smd] ∈ ofType M N.defined ∧ [x, l] ∈ ofType M N.event) ∧
      ((∀ x, [x, readOp] ∉ ofType M N.event) → l ≠ readOp) := by
  obtain ⟨_, t, ht, htl, _, _⟩ := (Admissibility.links_iff_adm _ _ c e l).mp hl
  obtain ⟨x, hxd, hx⟩ := transition_of N du M hb t ht
  rw [htl] at hx
  refine ⟨⟨x, hxd, hx⟩, fun hn hr => ?_⟩
  subst hr
  exact hn x hx

theorem ofMachine_iff (N : Machine) (M : List Fact) (hb : Binary M N.instOf) (e : String) :
    ofMachine N M e = true ↔ ∃ ty, [e, ty] ∈ ofType M N.instOf ∧ [N.smd, ty] ∈ ofType M N.forType := by
  unfold ofMachine
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hx⟩
    match r, hb r hr, hr, hx with
    | [a, b], _, hr, hx =>
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, Bool.and_eq_true, List.contains_iff_mem,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hx
      obtain ⟨rfl, hm⟩ := hx
      exact ⟨b, hr, hm⟩
  · rintro ⟨ty, h1, h2⟩
    refine ⟨[e, ty], h1, ?_⟩
    simp only [List.head?_cons, beq_self_eq_true, Bool.true_and, List.contains_iff_mem]
    simpa using h2

/-- Where at most one of the entity's types has a machine, the machine is for one of its types exactly where it is for
that one, the type the engine picks (ui:mt_hits, ui:mt_pick). -/
theorem ofMachine_one (N : Machine) (M : List Fact) (hb : Binary M N.instOf) (e ty : String)
    (h : OneMachineType N M e) (hty : [e, ty] ∈ ofType M N.instOf) (hm : HasMachine N M ty) :
    ofMachine N M e = true ↔ [N.smd, ty] ∈ ofType M N.forType := by
  rw [ofMachine_iff N M hb]
  constructor
  · rintro ⟨ty', h1, h2⟩
    rw [h ty' ty h1 hty ⟨N.smd, h2⟩ hm] at h2
    exact h2
  · intro h2; exact ⟨ty, hty, h2⟩

/-- An entity is held exactly where the machine is for one of its types. -/
theorem held_ofMachine (N : Machine) (M : List Fact) (e : String) :
    e ∈ (admPop N M).holds ↔ ofMachine N M e = true := by
  simp only [admPop, List.mem_filter, List.mem_eraseDups, List.mem_filterMap]
  refine ⟨fun h => h.2, fun hm => ⟨?_, hm⟩⟩
  have hm' := hm
  unfold ofMachine at hm'
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.mp hm'
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact ⟨r, hr, hx.1⟩

/-- The entities held are exactly those of a type the machine is for. -/
theorem held_iff (N : Machine) (M : List Fact) (hb : Binary M N.instOf) (e : String) :
    e ∈ (admPop N M).holds ↔ ∃ ty, [e, ty] ∈ ofType M N.instOf ∧ [N.smd, ty] ∈ ofType M N.forType :=
  (held_ofMachine N M e).trans (ofMachine_iff N M hb e)

/-- An entity that has links is of a type the machine is for. -/
theorem held_of_machine (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.instOf) (c e l : String)
    (hl : l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e) :
    ∃ ty, [e, ty] ∈ ofType M N.instOf ∧ [N.smd, ty] ∈ ofType M N.forType := by
  obtain ⟨he, _⟩ := (Admissibility.links_iff_adm _ _ c e l).mp hl
  simp only [admPop, List.mem_filter] at he
  exact (ofMachine_iff N M hb e).mp he.2

theorem ofType_mem {P : List Fact} {ft : String} {x : List String} (h : x ∈ ofType P ft) : (ft, x) ∈ P := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨f, ⟨hf, hft⟩, hfx⟩ := h
  rw [← hft, ← hfx]; exact hf

/-- The status the machine starts at is one M holds initial in it. -/
theorem initialOf_mem (N : Machine) (M : List Fact) (s : String) (h : initialOf N M = some s) :
    [s, N.smd] ∈ ofType M N.initial := by
  unfold initialOf at h
  obtain ⟨r, hr, hf⟩ := List.exists_of_findSome?_eq_some h
  rcases r with _ | ⟨a, _ | ⟨m, _ | ⟨x, rest⟩⟩⟩ <;> simp at hf
  obtain ⟨rfl, rfl⟩ := hf
  exact hr

/-- The machine starts somewhere wherever M holds a status initial in it. -/
theorem initialOf_isSome (N : Machine) (M : List Fact) (s : String) (h : [s, N.smd] ∈ ofType M N.initial) :
    (initialOf N M).isSome := by
  unfold initialOf
  rw [List.findSome?_isSome_iff]
  exact ⟨[s, N.smd], h, by simp⟩

/-- Where M holds at most one status initial in the machine, the machine starts at the one M holds. -/
theorem initialOf_one {N : Machine} {M : List Fact} {s : String}
    (hu : ∀ s₁ s₂, [s₁, N.smd] ∈ ofType M N.initial → [s₂, N.smd] ∈ ofType M N.initial → s₁ = s₂)
    (h : [s, N.smd] ∈ ofType M N.initial) : initialOf N M = some s := by
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (initialOf_isSome N M s h)
  rw [hs', hu s' s (initialOf_mem N M s' hs') h]

/-- An entity's status is the one M stores for it, where no two of M's stored statuses share an entity. -/
theorem status_stored {N : Machine} {M : List Fact} {e s : String} (hu : (ucSpec M N.current [0]).isEmpty = true)
    (hb : Binary M N.current) (h : [e, s] ∈ ofType M N.current) : (admPop N M).status e = some s := by
  show (second M N.current e).or _ = some s
  rw [second_of_uc hu hb h, Option.some_or]

/-- An entity M stores no status for has the status the machine starts at where it is of a type the machine is for,
and none otherwise. -/
theorem status_unstored {N : Machine} {M : List Fact} {e : String} (hb : Binary M N.current)
    (h : ∀ s, [e, s] ∉ ofType M N.current) :
    (admPop N M).status e = if ofMachine N M e then initialOf N M else none := by
  show (second M N.current e).or _ = _
  rw [second_none hb h, Option.none_or]

/-- Where M holds the uniqueness of a stored status, an entity's status is s exactly where M stores s for it, or stores
none for it, the entity is of a type the machine is for, and s is the status the machine starts at. -/
theorem status_iff {N : Machine} {M : List Fact} (hu : (ucSpec M N.current [0]).isEmpty = true)
    (hb : Binary M N.current) (hbi : Binary M N.instOf) (e s : String) :
    (admPop N M).status e = some s ↔ [e, s] ∈ ofType M N.current ∨ ((∀ s', [e, s'] ∉ ofType M N.current) ∧
      (∃ ty, [e, ty] ∈ ofType M N.instOf ∧ [N.smd, ty] ∈ ofType M N.forType) ∧ initialOf N M = some s) := by
  rw [← ofMachine_iff N M hbi e]
  by_cases hst : ∃ s', [e, s'] ∈ ofType M N.current
  · obtain ⟨s', hs'⟩ := hst
    rw [status_stored hu hb hs']
    constructor
    · intro h
      rw [Option.some.inj h] at hs'
      exact Or.inl hs'
    · rintro (h | ⟨hn, -, -⟩)
      · have he : s' = s := (List.cons.inj (List.cons.inj (uc_unique hu hs' h (by simp) (by simp))).2).1
        rw [he]
      · exact absurd hs' (hn s')
  · have hn : ∀ s', [e, s'] ∉ ofType M N.current := fun s' h => hst ⟨s', h⟩
    rw [status_unstored hb hn]
    constructor
    · intro h
      by_cases hm : ofMachine N M e = true
      · simp only [hm, ↓reduceIte] at h
        exact Or.inr ⟨hn, hm, h⟩
      · simp [hm] at h
    · rintro (h | ⟨-, hm, h⟩)
      · exact absurd h (hn s)
      · simp only [hm, ↓reduceIte]
        exact h

/-- The fact types the machine reads besides the statuses M stores: the types of its entities, its transitions, and
where it starts. -/
def readFTs (N : Machine) : List String := [N.instOf, N.forType, N.defined, N.from, N.event, N.to, N.initial]

/-- The fact types the machine is read from: the statuses M stores, and the rest it reads. -/
def machFTs (N : Machine) : List String := N.current :: readFTs N

/-- Populations that hold the same facts of the fact types the machine reads read the same transitions. -/
theorem admSchema_congr (N : Machine) (du : Bool) {M P : List Fact}
    (h : ∀ ft ∈ readFTs N, ofType M ft = ofType P ft) : admSchema N du M = admSchema N du P := by
  have hd := h N.defined (by simp [readFTs])
  have hf := h N.from (by simp [readFTs])
  have he := h N.event (by simp [readFTs])
  have ht := h N.to (by simp [readFTs])
  simp only [admSchema, second, hd, hf, he, ht]

/-- Populations that hold the same facts of the fact types the machine reads start the machine at the same status. -/
theorem initialOf_congr (N : Machine) {M P : List Fact} (h : ∀ ft ∈ readFTs N, ofType M ft = ofType P ft) :
    initialOf N M = initialOf N P := by
  simp only [initialOf, h N.initial (by simp [readFTs])]

/-- Populations that hold the same facts of the fact types the machine reads read the same types of an entity. -/
theorem ofMachine_congr (N : Machine) {M P : List Fact} (h : ∀ ft ∈ readFTs N, ofType M ft = ofType P ft)
    (e : String) : ofMachine N M e = ofMachine N P e := by
  simp only [ofMachine, h N.instOf (by simp [readFTs]), h N.forType (by simp [readFTs])]

/-- Populations that hold the same facts of the machine's fact types read each entity's status alike. -/
theorem status_congr (N : Machine) {M P : List Fact} (h : ∀ ft ∈ machFTs N, ofType M ft = ofType P ft)
    (e : String) : (admPop N M).status e = (admPop N P).status e := by
  have hr : ∀ ft ∈ readFTs N, ofType M ft = ofType P ft := fun ft hft => h ft (List.mem_cons_of_mem _ hft)
  show (second M N.current e).or (if ofMachine N M e then initialOf N M else none) =
    (second P N.current e).or (if ofMachine N P e then initialOf N P else none)
  rw [ofMachine_congr N hr, initialOf_congr N hr]
  simp only [second, h N.current List.mem_cons_self]

/-- Where no rule or aggregate derives a fact type the machine is read from and the input holds none, the model of the
entered facts holds the facts of those fact types the population holds. -/
theorem machine_close (S : CSchema) (N : Machine) (P I : List Fact) (hr : ∀ r ∈ S.lv, r.head ∉ machFTs N)
    (hI : ∀ f ∈ I, f.1 ∉ machFTs N) :
    ∀ ft ∈ machFTs N, ofType (modelSpec S (entered S.lv (P ++ I))) ft = ofType P ft := by
  intro ft hft
  rw [ofType_modelSpec S _ (fun r hr' he => hr r hr' (he ▸ hft)),
    ofType_entered S.lv _ ft (Or.inr fun r hr' he => hr r hr' (he ▸ hft)), ofType_append]
  have hI' : ofType I ft = [] := by
    simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
    intro f hf hfe
    exact hI f hf (hfe ▸ hft)
  rw [hI', List.append_nil]

/-- Where no rule or aggregate derives a fact type the machine is read from and the input holds none, the app's create
moves no status: the population it commits from a population and an input reads the same transitions and every entity's
status as the population did. -/
theorem commit_keeps_machine (S : CSchema) (N : Machine) (du : Bool) (P I : List Fact)
    (hr : ∀ r ∈ S.lv, r.head ∉ machFTs N) (hI : ∀ f ∈ I, f.1 ∉ machFTs N) :
    admSchema N du (modelSpec S (entered S.lv (P ++ I))) = admSchema N du P ∧
      ∀ e, (admPop N (modelSpec S (entered S.lv (P ++ I)))).status e = (admPop N P).status e :=
  have h := machine_close S N P I hr hI
  ⟨admSchema_congr N du fun ft hft => h ft (List.mem_cons_of_mem _ hft), status_congr N h⟩

/-- A fact type's first fact that leads with x is the one found before anything appended after the population. -/
theorem second_append_of_some {P X : List Fact} {ft x y : String} (h : second P ft x = some y) :
    second (P ++ X) ft x = some y := by
  unfold second at h ⊢
  rw [ofType_append, List.find?_append]
  cases hf : (ofType P ft).find? (·.head? == some x) with
  | none => simp [hf] at h
  | some r => simpa [hf] using h

/-- The app's create keeps every status the population stores, one for each entity, where no rule or aggregate derives
the status fact type, or where it is the one a machine's step writes (stepHeads), as the metamodel's is: the entered
facts keep the population's facts of that fact type in its order, the strata closed in order only add facts after them
(modelSpec_appends), and the machine reads an entity's status off the first status fact the population stores for it, so
whatever the input asserts, another status for the entity included, the entity keeps the status it stores. An entity
that stores none takes a status the input asserts for it: the engine takes no POST or PUT of the stored status, a fact
type the metamodel marks derived and stored (main:owned_write, main:owned_refusal), and the app's create refuses an
input only where what it commits does not validate. -/
theorem stored_status_kept (S : CSchema) (N : Machine) (P I : List Fact) {e s : String}
    (hr : N.current ∈ stepHeads ∨ ∀ r ∈ S.lv, r.head ≠ N.current)
    (hu : (ucSpec P N.current [0]).isEmpty = true) (hb : Binary P N.current) (h : [e, s] ∈ ofType P N.current) :
    (admPop N (modelSpec S (entered S.lv (P ++ I)))).status e = some s := by
  obtain ⟨B, hB, -⟩ := modelSpec_appends S (entered S.lv (P ++ I))
  have hs : second (entered S.lv P) N.current e = some s := by
    unfold second
    rw [ofType_entered S.lv P N.current hr]
    exact second_of_uc hu hb h
  show (second (modelSpec S (entered S.lv (P ++ I))) N.current e).or _ = some s
  rw [hB, entered_append, List.append_assoc, second_append_of_some hs, Option.some_or]

/-- Where every element satisfying p satisfies q, filtering by q first finds what p finds. -/
theorem find?_filter_of {α : Type} (L : List α) (p q : α → Bool) (h : ∀ a ∈ L, p a = true → q a = true) :
    (L.filter q).find? p = L.find? p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hq : q a = true
    · simp only [List.filter_cons, hq, ↓reduceIte, List.find?_cons, ih']
    · have hp : p a = false := by
        cases hpa : p a
        · rfl
        · exact absurd (h a List.mem_cons_self hpa) hq
      simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hp, ih']

/-- Taking out an entity's facts of a fact type takes out those of the fact type that lead with it. -/
theorem ofType_unstore (D : List Fact) (c e : String) :
    ofType (D.filter fun f => !(f.1 == c && f.2.head? == some e)) c =
      (ofType D c).filter fun r => !(r.head? == some e) := by
  simp only [ofType, List.filter_filter, List.filter_map]
  congr 1
  apply List.filter_congr
  intro f _
  cases (f.1 == c) <;> simp

/-- Replacing an entity's facts of a fact type c leaves every other fact type's facts as they were. -/
theorem ofType_restored (D : List Fact) (c e ft : String) (x : List String) (h : ft ≠ c) :
    ofType (D.filter (fun f => !(f.1 == c && f.2.head? == some e)) ++ [(c, x)]) ft = ofType D ft := by
  have h1 : ofType [(c, x)] ft = [] := by simp [ofType, Ne.symm h]
  rw [ofType_append, h1, List.append_nil]
  simp only [ofType, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f _
  cases hb : (f.1 == ft)
  · simp
  · have hf : f.1 = ft := by simpa using hb
    have hc : (ft == c) = false := by simpa using h
    simp [hf, hc]

/-- An entity whose facts of a fact type are replaced by one naming t: the reading answers t of it. -/
theorem second_restored (D : List Fact) (c e t : String) :
    second (D.filter (fun f => !(f.1 == c && f.2.head? == some e)) ++ [(c, [e, t])]) c e = some t := by
  unfold second
  rw [ofType_append, ofType_unstore, List.find?_append]
  have h0 : ((ofType D c).filter fun r => !(r.head? == some e)).find? (·.head? == some e) = none := by
    rw [List.find?_eq_none]
    intro r hr hre
    simp [hre] at hr
  rw [h0, Option.none_or]
  simp [ofType]

/-- Replacing one entity's facts of a fact type leaves what the reading answers of every other entity. -/
theorem second_restored_ne (D : List Fact) (c e e' t : String) (h : e' ≠ e) :
    second (D.filter (fun f => !(f.1 == c && f.2.head? == some e)) ++ [(c, [e, t])]) c e' = second D c e' := by
  unfold second
  have h1 : (ofType [(c, [e, t])] c).find? (·.head? == some e') = none := by simp [ofType, Ne.symm h]
  rw [ofType_append, ofType_unstore, List.find?_append, h1, Option.or_none]
  congr 1
  apply find?_filter_of
  intro r _ hr
  simp only [beq_iff_eq] at hr
  simp [hr, h]

/-- Proposition 2's live step, as a write stores it (store:step_status): for an event of fact type l and an entity e of
a type the machine is for (store:step_cands), where the machine read off D has a transition of the event from e's
status, e's stored statuses are replaced by one naming the transition's target; otherwise D is left as it is. -/
def moveSpec (N : Machine) (D : List Fact) (l e : String) : List Fact :=
  if ofMachine N D e then
    match (admPop N D).status e with
    | some s =>
      match (admSchema N false D).transitions.find? (fun t => t.label == l && t.source == s) with
      | some t => D.filter (fun f => !(f.1 == N.current && f.2.head? == some e)) ++ [(N.current, [e, t.target])]
      | none => D
    | none => D
  else D

/-- Events moved in arrival order for e, one move each. -/
def movesSpec (N : Machine) (D : List Fact) (e : String) : List Admissibility.Event → List Fact
  | [] => D
  | ev :: E => movesSpec N (moveSpec N D ev.label e) e E

/-- The one-based position of the machine's role in a trigger's primary reading. Prefer the exact
object type, falling back to its supertypes only if absent. An ambiguous reading binds no role. -/
def triggerRole? (ty : String) (types players : List String) : Option Nat := do
  let direct := players.zipIdx.filter fun (p, _) => p == ty
  let roles := if direct.isEmpty then players.zipIdx.filter fun (p, _) => types.contains p else direct
  let [(_, i)] := roles | none
  return i + 1

/-- One machine's object type, its supertypes and the role players of the primary reading of each
trigger fact type. These are schema inputs, independent of the values in a write. -/
structure TriggerRoles where
  ty : String
  supertypes : List String
  players : String → Option (List String)

/-- Bind a trigger against the frozen declarations and the types held by the population. Only
the value in the selected role can move, even when the same identifier plays another role. -/
def triggerPlayer? (N : Machine) (R : TriggerRoles) (D : List Fact) (f : Fact) : Option String := do
  let players ← R.players f.1
  guard (players.length == f.2.length)
  let pos ← triggerRole? R.ty R.supertypes players
  let e ← f.2[pos - 1]?
  guard ((ofType D N.forType).contains [N.smd, R.ty] && (ofType D N.instOf).contains [e, R.ty])
  guard ((admSchema N false D).transitions.any (·.label == f.1))
  return e

/-- A write's moves for e in input order. Bind against D throughout, moving from each new status. -/
def writeMoves (N : Machine) (R : TriggerRoles) (D I : List Fact) (e : String) : List Fact :=
  I.foldl (fun M f => if triggerPlayer? N R D f = some e then moveSpec N M f.1 e else M) D

/-- The subsequence of trigger facts for e, with occurrence times supplied by the caller. -/
def triggerEvents (N : Machine) (R : TriggerRoles) (D I : List Fact) (e : String) (stamp : Fact → Nat) :
    List Admissibility.Event :=
  (I.filter fun f => triggerPlayer? N R D f == some e).map fun f => ⟨stamp f, f.1⟩

/-- Folding the write is exactly moving over the chosen events. Their stamps do not affect live order. -/
theorem writeMoves_eq_movesSpec (N : Machine) (R : TriggerRoles) (D I : List Fact) (e : String)
    (stamp : Fact → Nat) :
    writeMoves N R D I e = movesSpec N D e (triggerEvents N R D I e stamp) := by
  suffices ∀ M : List Fact,
      I.foldl (fun A f => if triggerPlayer? N R D f = some e then moveSpec N A f.1 e else A) M =
        movesSpec N M e (triggerEvents N R D I e stamp) from this D
  unfold triggerEvents
  induction I with
  | nil => intro M; rfl
  | cons f I ih =>
    intro M
    by_cases h : triggerPlayer? N R D f = some e <;>
      simp [beq_iff_eq, h, movesSpec, ih]

/-- Inserting an unrelated fact anywhere leaves the whole fold unchanged, including when e occurs
in a different role of the very same trigger. The declarations and initial state D are fixed. -/
theorem writeMoves_ignore (N : Machine) (R : TriggerRoles) (D pre post : List Fact) (e : String) (f : Fact)
    (h : triggerPlayer? N R D f ≠ some e) :
    writeMoves N R D (pre ++ f :: post) e = writeMoves N R D (pre ++ post) e := by
  simp [writeMoves, List.foldl_append, h]

/-- A move changes no fact of a fact type other than the stored statuses. -/
theorem ofType_move (N : Machine) (D : List Fact) (l e ft : String) (h : ft ≠ N.current) :
    ofType (moveSpec N D l e) ft = ofType D ft := by
  unfold moveSpec
  split
  · split
    · split
      · exact ofType_restored D N.current e ft _ h
      · rfl
    · rfl
  · rfl

/-- A move leaves the facts of the fact types the machine reads besides the stored statuses as D holds them, where the
stored statuses are a fact type of their own. -/
theorem move_reads (N : Machine) (D : List Fact) (l e : String) (hc : N.current ∉ readFTs N) :
    ∀ ft ∈ readFTs N, ofType (moveSpec N D l e) ft = ofType D ft :=
  fun ft hft => ofType_move N D l e ft fun h => hc (h ▸ hft)

/-- A move leaves the transitions as they were. -/
theorem move_schema (N : Machine) (du : Bool) (D : List Fact) (l e : String) (hc : N.current ∉ readFTs N) :
    admSchema N du (moveSpec N D l e) = admSchema N du D :=
  admSchema_congr N du (move_reads N D l e hc)

/-- A move takes an entity of a type the machine is for by the transition of its event from its status: its status after
the move is what Admissibility.step answers of the event. -/
theorem move_status (N : Machine) (du : Bool) (D : List Fact) (l e : String) (τ : Nat) (hm : ofMachine N D e = true) :
    (admPop N (moveSpec N D l e)).status e =
      ((admPop N D).status e).map fun s => Admissibility.step (admSchema N du D) s ⟨τ, l⟩ := by
  have ht : (admSchema N du D).transitions = (admSchema N false D).transitions := rfl
  cases hs : (admPop N D).status e with
  | none =>
    unfold moveSpec
    simp only [hm, ↓reduceIte]
    rw [hs]
    exact hs
  | some s =>
    unfold moveSpec
    simp only [hm, ↓reduceIte]
    rw [hs]
    simp only [Option.map_some, Admissibility.step, ht]
    cases hf : (admSchema N false D).transitions.find? (fun t => t.label == l && t.source == s) with
    | none => exact hs
    | some t =>
      show (second (D.filter (fun f => !(f.1 == N.current && f.2.head? == some e)) ++
        [(N.current, [e, t.target])]) N.current e).or _ = some t.target
      rw [second_restored, Option.some_or]

/-- A move leaves every other entity's status as it was. -/
theorem move_frame (N : Machine) (D : List Fact) (l e e' : String) (hc : N.current ∉ readFTs N) (h : e' ≠ e) :
    (admPop N (moveSpec N D l e)).status e' = (admPop N D).status e' := by
  have hr := move_reads N D l e hc
  show (second (moveSpec N D l e) N.current e').or
      (if ofMachine N (moveSpec N D l e) e' then initialOf N (moveSpec N D l e) else none) =
    (second D N.current e').or (if ofMachine N D e' then initialOf N D else none)
  rw [ofMachine_congr N hr, initialOf_congr N hr]
  congr 1
  unfold moveSpec
  split
  · split
    · split
      · exact second_restored_ne D N.current e e' _ h
      · rfl
    · rfl
  · rfl

/-- A move takes e where the command does: where the command for l and e, entered by c, commits over the machine read
off D, e's status after the move is its status after the command. -/
theorem move_command (N : Machine) (du : Bool) (D : List Fact) (l e c : String)
    (hk : (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).commits = true) :
    (admPop N (moveSpec N D l e)).status e =
      (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).after.status e := by
  have hm : ofMachine N D e = true := by
    refine (held_ofMachine N D e).mp (List.contains_iff_mem.mp ?_)
    cases hc : (admPop N D).holds.contains e
    · unfold Admissibility.create at hk
      simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk
    · rfl
  rw [move_status N du D l e 0 hm]
  cases hs : (admPop N D).status e with
  | none =>
    unfold Admissibility.create
    split <;> simp [hs]
  | some s =>
    rw [Admissibility.create_step _ _ c e l s 0 hs hk]
    rfl

/-- Moves in arrival order are the live machine: for an entity the population holds, the events moved one at a time take
it from its status to the live machine's state over them. -/
theorem moves_live (N : Machine) (du : Bool) (e : String) (hc : N.current ∉ readFTs N) :
    ∀ (E : List Admissibility.Event) (D : List Fact) (s0 : String), e ∈ (admPop N D).holds →
      (admPop N D).status e = some s0 →
      (admPop N (movesSpec N D e E)).status e = some (Admissibility.live (admSchema N du D) s0 E)
  | [], _, _, _, hs => hs
  | ev :: E, D, s0, he, hs => by
    have hm := (held_ofMachine N D e).mp he
    have h1 := move_status N du D ev.label e ev.time hm
    simp only [hs, Option.map_some] at h1
    have he' : e ∈ (admPop N (moveSpec N D ev.label e)).holds := by
      rw [held_ofMachine, ofMachine_congr N (move_reads N D ev.label e hc)]
      exact hm
    rw [movesSpec, Admissibility.live, moves_live N du e hc E _ _ he' h1, move_schema N du D ev.label e hc]

/-- The app's controls, for any choice of whether the app declares a user. Read off the population M the app commits for
a well-formed schema whose rules and aggregates derive pairs of an entity's type, its stored status, and a transition's
event and target (the mu's create commits it where each fact type a uniqueness constraint spans holds fewer than
2^63 - 1 of its facts and each aggregate's fold answers on each of its groups), where it holds the uniqueness of an
entity's stored status, of a transition's event and of its
target: an entity's status is the one M stores for it, or where M stores none and the entity is of a type the machine is
for, the status the machine starts at, a status M holds initial in the machine and the one wherever M holds at most one;
each transition defined in the machine with a source, an event and a target is read whole, labeled by its event; every
link is an event M holds for a transition of the machine, and none is readOp where M holds no event so named; the
entities held are exactly those of a type the machine is for, and where at most one of an entity's types has a machine,
the machine is for it exactly where it is for that type; no grant is of the empty caller; where no rule or aggregate
derives the designation fact type or a fact type the population and the input designate, M's grants are theirs; for
every caller, the links for an entity are exactly the operationally admissible labels (Theorem 2) and exactly the labels
whose
commands, as Admissibility's create runs them over the machine read off M, commit and fire; and navigation (navigate, so
defined) offers a caller who may read those links, and one who may not, nothing. -/
theorem controls_mu (reg : Reg) (S : CSchema) (hS : WF S)
    (P I : List Fact) (N : Machine) (h : BinOn [N.instOf, N.current, N.event, N.to] (P ++ I))
    (hp : PosOn S.mcPos (P ++ I))
    (hN : RulesOn [N.instOf, N.current, N.event, N.to] S.rules)
    (hNa : AggsOn [N.instOf, N.current, N.event, N.to] S.aggs)
    (hcu : (N.current, [0]) ∈ S.ucs) (hev : (N.event, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs)
    (du : Bool) :
    let M := modelSpec S (entered S.lv (P ++ I))
    validSpec S M = true →
      (VerdictsFit S M → answersSpec S (entered S.lv (P ++ I)) = true →
        Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV) ∧
      (∀ e s, (admPop N M).status e = some s ↔ (N.current, [e, s]) ∈ M ∨ ((∀ s', (N.current, [e, s']) ∉ M) ∧
        (∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧ initialOf N M = some s)) ∧
      (∀ s, initialOf N M = some s → (N.initial, [s, N.smd]) ∈ M) ∧
      ((∀ s₁ s₂, (N.initial, [s₁, N.smd]) ∈ M → (N.initial, [s₂, N.smd]) ∈ M → s₁ = s₂) →
        ∀ s, (N.initial, [s, N.smd]) ∈ M → initialOf N M = some s) ∧
      (∀ t ev s s', (N.defined, [t, N.smd]) ∈ M → (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M →
        (N.to, [t, s']) ∈ M → (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        (∃ x, (N.defined, [x, N.smd]) ∈ M ∧ (N.event, [x, l]) ∈ M) ∧
        ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e, e ∈ (admPop N M).holds ↔ ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e ty, OneMachineType N M e → (N.instOf, [e, ty]) ∈ M → HasMachine N M ty →
        (ofMachine N M e = true ↔ (N.forType, [N.smd, ty]) ∈ M)) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
      (GrantsAsserted S.lv (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) ∧
      (∀ c e, mayRead c M = true →
        navigate N du M c e = Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      (∀ c e, mayRead c M = false → navigate N du M c e = []) := by
  intro M hv
  have hbin : BinOn [N.instOf, N.current, N.event, N.to] M := modelSpec_binOn hN hNa _ (binOn_entered S.lv h)
  have hbe : Binary M N.event := binOn_binary hbin (by simp)
  have hbi : Binary M N.instOf := binOn_binary hbin List.mem_cons_self
  have hbt : Binary M N.to := binOn_binary hbin (by simp)
  have hbc : Binary M N.current := binOn_binary hbin (by simp)
  refine ⟨?_, fun e s => ?_, fun s hs => ofType_mem (initialOf_mem N M s hs),
    fun hu s hs => initialOf_one (fun s₁ s₂ h₁ h₂ => hu s₁ s₂ (ofType_mem h₁) (ofType_mem h₂)) (mem_ofType_of hs),
    fun t ev s s' hd hf he ht => ?_, fun c e l hl => ?_,
    fun c e l hl => ?_, fun e => ?_, fun e ty h1 hty hm => ?_, fun c l hcl => fireGrants_tagged M c l hcl,
    fun hg => ?_, fun c e l => Admissibility.links_iff_adm _ _ c e l,
    fun c e l => Admissibility.links_iff_fires _ _ c e l, fun c e hr => by simp [navigate, hr],
    fun c e hr => by simp [navigate, hr]⟩
  · intro hR hA
    rw [createW_lambda reg S hS P I hp hR hA]
    simp only [createWSpec, M] at hv ⊢
    simp only [hv, ↓reduceIte]
  · rw [status_iff (uc_of_valid hv hcu) hbc hbi e s]
    constructor
    · rintro (h1 | ⟨h1, ⟨ty, h2, h3⟩, h4⟩)
      · exact Or.inl (ofType_mem h1)
      · exact Or.inr ⟨fun s' h' => h1 s' (mem_ofType_of h'), ⟨ty, ofType_mem h2, ofType_mem h3⟩, h4⟩
    · rintro (h1 | ⟨h1, ⟨ty, h2, h3⟩, h4⟩)
      · exact Or.inl (mem_ofType_of h1)
      · exact Or.inr ⟨fun s' h' => h1 s' (ofType_mem h'), ⟨ty, mem_ofType_of h2, mem_ofType_of h3⟩, h4⟩
  · simp only [admSchema, List.mem_filterMap]
    refine ⟨[t, s], mem_ofType_of hf, ?_⟩
    simp [mem_ofType_of hd, second_of_uc (uc_of_valid hv hev) hbe (mem_ofType_of he),
      second_of_uc (uc_of_valid hv hto) hbt (mem_ofType_of ht)]
  · obtain ⟨⟨x, hxd, hx⟩, hn⟩ := labels_events N du M hbe c e l hl
    exact ⟨⟨x, ofType_mem hxd, ofType_mem hx⟩, fun hno => hn fun y hy => hno y (ofType_mem hy)⟩
  · obtain ⟨ty, h1, h2⟩ := held_of_machine N du M hbi c e l hl
    exact ⟨ty, ofType_mem h1, ofType_mem h2⟩
  · rw [held_iff N M hbi e]
    constructor
    · rintro ⟨ty, h1, h2⟩
      exact ⟨ty, ofType_mem h1, ofType_mem h2⟩
    · rintro ⟨ty, h1, h2⟩
      exact ⟨ty, mem_ofType_of h1, mem_ofType_of h2⟩
  · rw [ofMachine_one N M hbi e ty h1 (mem_ofType_of hty) hm]
    exact ⟨ofType_mem, mem_ofType_of⟩
  · simp only [admPop, fireGrants]
    rw [(grantRows_model _ _ hg).2]

/-- A hand model of fixture:gate-ops-machine, fixture:gate-ops-store with its machines declared: the app designates
`User may Operation`, sal may `Note has Stamp`; the Note machine is for Note and starts at Draft, and t1, defined in it
and triggered by `Note has Stamp`, goes from Draft to Stamped; t2, defined in another machine and triggered by the same
event, goes from Draft to Filed. n1 and n2 are Notes, and n1 has a body and a stamp, as fixture:noted-store files them.
The stamp is filed under its event's name: the model names a fact type once, where the engine files it under its id and
names the event by its reading (main:event_ftid). n1 stores the status Stamped, the move its stamp made, keyed by n1
where a served store keys it by n1's machine (main:sm_id); the fixture, which is not served, stores no status, and the
engine answers n1's by its fold over the stamp (main:status_folded), which gives the same. -/
def gateOps : List Fact :=
  [("AppAnswersAuthorizationWithFactType", ["probe-app", "UserMayOperation"]),
   ("UserMayOperation", ["sal", "Note has Stamp"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["n1", "Note"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["n2", "Note"]),
   ("StateMachineDefinitionIsForObjectType", ["Note", "Note"]),
   ("StateMachineDefinitionIsForObjectType", ["Other", "Other"]),
   ("StatusIsInitialInStateMachineDefinition", ["Draft", "Note"]),
   ("StatusIsInitialInStateMachineDefinition", ["Draft", "Other"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["t1", "Note"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["t2", "Other"]),
   ("TransitionIsFromStatus", ["t1", "Draft"]),
   ("TransitionIsFromStatus", ["t2", "Draft"]),
   ("TransitionIsTriggeredByEventType", ["t1", "Note has Stamp"]),
   ("TransitionIsTriggeredByEventType", ["t2", "Note has Stamp"]),
   ("TransitionIsToStatus", ["t1", "Stamped"]),
   ("TransitionIsToStatus", ["t2", "Filed"]),
   ("NoteHasBody", ["n1", "Replaced the drum"]),
   ("Note has Stamp", ["n1", "T1"]),
   ("StateMachineIsCurrentlyInStatus", ["n1", "Stamped"])]

def gateOpsMachine : Machine :=
  { smd := "Note", forType := "StateMachineDefinitionIsForObjectType",
    instOf := "ObjectTypeInstanceIsInstanceOfObjectType", defined := "TransitionIsDefinedInStateMachineDefinition",
    «from» := "TransitionIsFromStatus", event := "TransitionIsTriggeredByEventType", to := "TransitionIsToStatus",
    initial := "StatusIsInitialInStateMachineDefinition", current := "StateMachineIsCurrentlyInStatus" }

/-- Over the hand model, n1 stands at its stored status Stamped, and n2, of which none is stored, at Draft, where the
Note machine starts; n2's transition t1 is offered to sal by its event, the operation the grant names, though sal holds
no grant of reading, and to no one else; t2, from the same status on the same event but of another machine, is offered
to no one; n1, at Stamped, is offered nothing; what a screen offers sal is nothing, since sal may not read; and the move
of n2's stamp stores n2 at Stamped. The links agree with case:a-transition-is-offered-by-its-event, in which the engine
answers each as its link ⟨button, event, target⟩: sal's over n2 is ⟨button, Note has Stamp, Stamped⟩ alone, every other
none. -/
theorem gate_ops_store :
    (admPop gateOpsMachine gateOps).status "n1" = some "Stamped" ∧
    (admPop gateOpsMachine gateOps).status "n2" = some "Draft" ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n2" =
      ["Note has Stamp"] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n1" = [] ∧
    navigate gateOpsMachine true gateOps "sal" "n2" = [] ∧
    (admPop gateOpsMachine (moveSpec gateOpsMachine gateOps "Note has Stamp" "n2")).status "n2" = some "Stamped" := by
  decide

end Core
