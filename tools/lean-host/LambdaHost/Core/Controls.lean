import LambdaHost.Core.Grant
import LambdaHost.Admissibility
/-
THE CONTROLS AN APP GENERATES ARE READ OFF THE FACTS IT COMMITS. Theorem 2 (LambdaHost.Admissibility) is stated over an
abstract schema and population: the transitions, which entities the population holds, each one's status, and the
grants. Here each is read off the population the app commits (the root's M), through the fact types the schema gives a
state machine (Machine: for an app compiled from readings, the names Core.ftKey gives the declared readings).

The machine is one machine, and it is the machine of the entities it reads, as ui:smd reads it: an entity is held
exactly where it has a status (`status`, ⟨entity, status⟩) and one of its types (`instOf`, ⟨entity, object type⟩, as
Object Type Instance is instance of Object Type gives it, an entity having any number) is one the machine is for
(`forType`, ⟨machine, object type⟩, as State Machine Definition is for Object Type gives it) (held_iff). The engine
reads every type of the entity too, and picks the most specific that has a machine (ui:mt_hits, ui:mt_pick); the
subtype order it picks by is not modelled, so the two agree where at most one of the entity's types has a machine
(OneMachineType, ofMachine_one), which an app whose subtypes bear no machine of their own meets. A transition is one defined in the machine
(`defined`, ⟨transition, machine⟩, as Transition is defined in State Machine Definition), with its source from `from`
⟨transition, source⟩, its event from `event` ⟨transition, event type⟩, as Transition is triggered by Event Type gives
it, and its target from `to` ⟨transition, target⟩. So the model covers the transition leg of the engine's links for an
entity (main:links_for, auth:links over main:links_at, its transitions main:trs_at) for a machine with no nesting,
whose transitions are those defined in it, as main:machine_direct reads them; the machines nested in one and the
transitions a composite status passes to the statuses within it (main:machine_trs) are out of scope, as is a type an
entity has only by the subtype cone (ui:machine_type reads the cone, the facts here only what is filed). The nav leg of those links is the representation's
(Core.linksSpec, gated by reading).

A transition's label is its event, not the transition's id, since the event is the operation the engine asks of both
the transition's link and the write that fires it (auth:op_of_link, auth:op_of_write): a link ⟨source, event, target⟩
names its event, and a write of the event's fact type names the event (case:a-write-of-an-event-names-the-event). So
Theorem 2's links are the events the engine offers, each authorized by a grant of that event; the engine's case
case:a-transition-is-offered-by-its-event answers the links gate_ops_store states of its hand model.

The grants are those of Core.Grant, read off M as the representation's links read them, so an app has one notion of
grant: a fact ⟨caller, operation⟩ of the fact type M designates by its fact of `App answers authorization with Fact
Type`. Reading and firing are told apart by kind, not by a name: a link's operation is always an event M holds for a
transition of the machine, so a grant authorizes a firing only where its operation is such an event, and where M
holds no event named readOp, a grant ⟨caller, readOp⟩ authorizes none (labels_events). The empty caller holds no grant,
as the engine's gate refuses it. Theorem 2's "S declares no user" is free here (app_controls); the engine reads it as
whether M holds a designation, since an app that designates no authorization fact type permits every operation to
every caller (auth:default_policy), and app_controls_engine is that reading. The engine reads the first designation
fact and every one is read here; the two agree where every designation fact M holds designates what the first does
(OneDesign), and the grants are the same list where M holds at most one.

The links are not asked who may read: main:links_for offers a transition to a caller holding a grant of its event
whether or not it may read, as case:a-designation-of-operations-takes-the-operation-it-names commits its write. What
a screen offers a caller is those links where it may read and nothing where it may not (navigate): what fires, and
only for a caller the screen answers. The engine's screen builds its buttons apart from this (ui:transitions takes no
caller and offers every transition from the status, and the click is refused later), and is being brought in line
with main:links_for on another branch; navigate is not a statement about its present buttons. Since the links read
M, they are exactly the commands that fire on the next create over M. The engine gates a write over the population
before the input, so an input grants its own caller a transition only where the app is open; createF models no write
gate, so here what the input asserts counts once committed. Where no rule derives a grant (Core.GrantsAsserted), M's
grants are those of the population and the input. Only binary designations are modelled; unary and ternary ones are
out of scope.

Theorem 2 reads status as a function, and the reading here takes an entity's first status fact, and a transition's
first event and target facts. Each is the only one exactly where the app holds the uniqueness of that role, which is
all the hypotheses carry: "Each instance is in at most one Status", "Each Transition is triggered by at most one Event
Type", "Each Transition is to at most one Status". The mandatory part of a role is not assumed (the metamodel says a
transition is triggered by exactly one event type): where the schema has the three uniquenesses and the app commits,
every status fact of an entity is what the reading answers, and every transition of the machine with a source, an
event and a target is read whole, and a transition with no event or no target is no transition.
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
  status : String

/-- The second value of the first fact of a fact type that leads with x. -/
def second (P : List Fact) (ft x : String) : Option String :=
  ((ofType P ft).find? (·.head? == some x)).bind (·[1]?)

/-- The transitions of the machine the population holds: each defined in it, from its source, labelled by its event,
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

/-- The entities of the machine's types with a status in M, each one's status, and the grants M holds. -/
def admPop (N : Machine) (M : List Fact) : Admissibility.Population where
  holds := (((ofType M N.status).filterMap (·.head?)).eraseDups).filter (ofMachine N M)
  status e := second M N.status e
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

theorem mem_ofType_of {P : List Fact} {ft : String} {x : List String} (h : (ft, x) ∈ P) : x ∈ ofType P ft := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem uc_of_valid {S : CSchema} {M : List Fact} {ft : String} (hv : validSpec S M = true) (h : (ft, [0]) ∈ S.ucs) :
    (ucSpec M ft [0]).isEmpty = true := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1 _ h

/-- Every transition read is defined in the machine, and its label is an event M holds for it. -/
theorem transition_of (N : Machine) (du : Bool) (M : List Fact) (hb : Binary M N.event)
    (tr : Admissibility.Transition) (ht : tr ∈ (admSchema N du M).transitions) :
    ∃ x, [x, N.smd] ∈ ofType M N.defined ∧ [x, tr.label] ∈ ofType M N.event := by
  simp only [admSchema, List.mem_filterMap] at ht
  obtain ⟨r, _, hr⟩ := ht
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
          exact ⟨x, List.contains_iff_mem.mp hd, mem_of_second hb he⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hr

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

/-- The entities held are exactly those with a status and a type the machine is for. -/
theorem held_iff (N : Machine) (M : List Fact) (hs : Binary M N.status) (hb : Binary M N.instOf) (e : String) :
    e ∈ (admPop N M).holds ↔
      (∃ s, [e, s] ∈ ofType M N.status) ∧ ∃ ty, [e, ty] ∈ ofType M N.instOf ∧ [N.smd, ty] ∈ ofType M N.forType := by
  simp only [admPop, List.mem_filter, List.mem_eraseDups, List.mem_filterMap, ofMachine_iff N M hb]
  constructor
  · rintro ⟨⟨r, hr, hh⟩, hm⟩
    match r, hs r hr, hr, hh with
    | [a, b], _, hr, hh =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨⟨b, hr⟩, hm⟩
  · rintro ⟨⟨s, hsr⟩, hm⟩
    exact ⟨⟨[e, s], hsr, rfl⟩, hm⟩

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

/-- The app's controls, for any choice of whether the app declares a user. Read off the population M the app commits
for an accepted schema, where it holds the uniqueness of an instance's status, of a transition's event and of its
target: each status fact is the entity's status; the entities held are exactly those with a status and a type the
machine is for, and where at most one of an entity's types has a machine, the machine is for it exactly where it is
for that type; each transition defined in the machine with a source, an event and a
target is read whole, labelled by its event; every link is an event M holds for a transition of the machine, and none
is readOp where M holds no event so named; no grant is of the empty caller; where no rule derives a grant M's grants
are those of the population and the input; for every caller, the links for an entity are exactly the operationally
admissible labels (Theorem 2) and exactly the commands that commit and fire when it enters them on M; and navigation
shows a caller who may read those links, and one who may not, nothing. -/
theorem app_controls (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (N : Machine) (h : BinOn (N.instOf :: S.binFTs) (P ++ I))
    (hst : (N.status, [0]) ∈ S.ucs) (hev : (N.event, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) (du : Bool) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
      (∀ t ev s s', (N.defined, [t, N.smd]) ∈ M → (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M →
        (N.to, [t, s']) ∈ M → (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        (∃ x, (N.defined, [x, N.smd]) ∈ M ∧ (N.event, [x, l]) ∈ M) ∧
        ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e, e ∈ (admPop N M).holds ↔
        (∃ s, (N.status, [e, s]) ∈ M) ∧ ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e ty, OneMachineType N M e → (N.instOf, [e, ty]) ∈ M → HasMachine N M ty →
        (ofMachine N M e = true ↔ (N.forType, [N.smd, ty]) ∈ M)) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
      (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) ∧
      (∀ c e, mayRead c M = true → navigate N du M c e = Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      (∀ c e, mayRead c M = false → navigate N du M c e = []) := by
  intro M hv
  have hbin := iter_binOn S.rules (readC?_sound hQ).2.2.2.2 n _ h
  have hbe : Binary M N.event := binOn_binary hbin (List.mem_cons_of_mem _ (uc_binFTs hev))
  have hbi : Binary M N.instOf := binOn_binary hbin List.mem_cons_self
  have hbs : Binary M N.status := binOn_binary hbin (List.mem_cons_of_mem _ (uc_binFTs hst))
  have hbt : Binary M N.to := binOn_binary hbin (List.mem_cons_of_mem _ (uc_binFTs hto))
  refine ⟨?_, fun e s hes => ?_, fun t ev s s' hd hf he ht => ?_, fun c e l hl => ?_, fun c e l hl => ?_,
    fun e => ?_, fun e ty h1 hty hm => ?_, fun c l hcl => fireGrants_tagged M c l hcl, fun hg => ?_,
    fun c e l => Admissibility.links_iff_adm _ _ c e l, fun c e l => Admissibility.links_iff_fires _ _ c e l,
    fun c e hr => by simp [navigate, hr], fun c e hr => by simp [navigate, hr]⟩
  · rw [app_from_facts reg Q S hQ n P I (binOn_tail h)]; simp only [createSpec, M] at hv ⊢; simp only [hv, ↓reduceIte]
  · exact second_of_uc (uc_of_valid hv hst) hbs (mem_ofType_of hes)
  · simp only [admSchema, List.mem_filterMap]
    refine ⟨[t, s], mem_ofType_of hf, ?_⟩
    simp [mem_ofType_of hd, second_of_uc (uc_of_valid hv hev) hbe (mem_ofType_of he),
      second_of_uc (uc_of_valid hv hto) hbt (mem_ofType_of ht)]
  · obtain ⟨⟨x, hxd, hx⟩, hn⟩ := labels_events N du M hbe c e l hl
    exact ⟨⟨x, ofType_mem hxd, ofType_mem hx⟩, fun hno => hn fun y hy => hno y (ofType_mem hy)⟩
  · obtain ⟨ty, h1, h2⟩ := held_of_machine N du M hbi c e l hl
    exact ⟨ty, ofType_mem h1, ofType_mem h2⟩
  · rw [held_iff N M hbs hbi e]
    constructor
    · rintro ⟨⟨s, hs⟩, ty, h1, h2⟩
      exact ⟨⟨s, ofType_mem hs⟩, ty, ofType_mem h1, ofType_mem h2⟩
    · rintro ⟨⟨s, hs⟩, ty, h1, h2⟩
      exact ⟨⟨s, mem_ofType_of hs⟩, ty, mem_ofType_of h1, mem_ofType_of h2⟩
  · rw [ofMachine_one N M hbi e ty h1 (mem_ofType_of hty) hm]
    exact ⟨ofType_mem, mem_ofType_of⟩
  · simp only [admPop, fireGrants]
    rw [(grantRows_iter _ _ hg n).2]

/-- The app's controls as the engine reads them: the app declares a user exactly where M holds a designation. Every
statement of app_controls holds of that reading; where every designation fact M holds designates what the first
does, who may read and each grant are those of the first, as the engine reads them; and where M holds at most one,
the grants are the first's as a list. -/
theorem app_controls_engine (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (N : Machine) (h : BinOn (N.instOf :: S.binFTs) (P ++ I))
    (hst : (N.status, [0]) ∈ S.ucs) (hev : (N.event, [0]) ∈ S.ucs) (hto : (N.to, [0]) ∈ S.ucs) :
    let M := iterSpec S.rules n (P ++ I)
    let du := !(designRows M).isEmpty
    validSpec S M = true →
      (Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
        (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
        (∀ t ev s s', (N.defined, [t, N.smd]) ∈ M → (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M →
          (N.to, [t, s']) ∈ M → (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
        (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
          (∃ x, (N.defined, [x, N.smd]) ∈ M ∧ (N.event, [x, l]) ∈ M) ∧
          ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
        (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
          ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
        (∀ e, e ∈ (admPop N M).holds ↔
          (∃ s, (N.status, [e, s]) ∈ M) ∧ ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
        (∀ e ty, OneMachineType N M e → (N.instOf, [e, ty]) ∈ M → HasMachine N M ty →
          (ofMachine N M e = true ↔ (N.forType, [N.smd, ty]) ∈ M)) ∧
        (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
        (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
        (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
          Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
        (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
          (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) ∧
        (∀ c e, mayRead c M = true →
          navigate N du M c e = Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
        (∀ c e, mayRead c M = false → navigate N du M c e = [])) ∧
      (OneDesign M → (∀ c, mayRead c M = mayReadFirst c M) ∧ ∀ x, x ∈ grantRows M ↔ x ∈ grantRowsFirst M) ∧
      ((designRows M).length ≤ 1 → grantRows M = grantRowsFirst M) := by
  intro M du hv
  exact ⟨app_controls reg Q S hQ n P I N h hst hev hto du hv,
    fun h1 => ⟨fun c => mayRead_first c M h1, grantRows_first M h1⟩, grantRows_eq_first M⟩

/-- A hand model of fixture:gate-ops-machine, fixture:gate-ops-store with its machines declared: the app designates
`User may Operation`, sal may `Note has Stamp`; the Note machine is for Note, and t1, defined in it and triggered by
`Note has Stamp`, goes from Draft to Stamped; t2, defined in another machine and triggered by the same event, goes
from Draft to Filed. n1 and n2 are Notes, at the statuses the engine's fold gives the fixture: n1, which holds a
stamp, at Stamped, and n2 at Draft. -/
def gateOps : List Fact :=
  [("AppAnswersAuthorizationWithFactType", ["probe-app", "UserMayOperation"]),
   ("UserMayOperation", ["sal", "Note has Stamp"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["n1", "Note"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["n2", "Note"]),
   ("StateMachineDefinitionIsForObjectType", ["Note", "Note"]),
   ("StateMachineDefinitionIsForObjectType", ["Other", "Other"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["t1", "Note"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["t2", "Other"]),
   ("TransitionIsFromStatus", ["t1", "Draft"]),
   ("TransitionIsFromStatus", ["t2", "Draft"]),
   ("TransitionIsTriggeredByEventType", ["t1", "Note has Stamp"]),
   ("TransitionIsTriggeredByEventType", ["t2", "Note has Stamp"]),
   ("TransitionIsToStatus", ["t1", "Stamped"]),
   ("TransitionIsToStatus", ["t2", "Filed"]),
   ("NoteIsInStatus", ["n1", "Stamped"]),
   ("NoteIsInStatus", ["n2", "Draft"])]

def gateOpsMachine : Machine :=
  { smd := "Note", forType := "StateMachineDefinitionIsForObjectType",
    instOf := "ObjectTypeInstanceIsInstanceOfObjectType", defined := "TransitionIsDefinedInStateMachineDefinition",
    «from» := "TransitionIsFromStatus", event := "TransitionIsTriggeredByEventType", to := "TransitionIsToStatus",
    status := "NoteIsInStatus" }

/-- Over the hand model, n2's transition t1 is offered to sal by its event, the operation the grant names, though sal
holds no grant of reading, and to no one else; t2, from the same status on the same event but of another machine, is
offered to no one; n1, at Stamped, is offered nothing; and what a screen offers sal is nothing, since sal may not read.
The links agree with case:a-transition-is-offered-by-its-event, in which the engine answers each as its link
⟨button, event, target⟩: sal's over n2 is ⟨button, Note has Stamp, Stamped⟩ alone, every other none. -/
theorem gate_ops_store :
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n2" =
      ["Note has Stamp"] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n1" = [] ∧
    navigate gateOpsMachine true gateOps "sal" "n2" = [] := by
  decide

end Core
