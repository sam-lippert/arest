import LambdaHost.Core.SchemaView
import LambdaHost.Core.Layout
import LambdaHost.Core.DesignReadings

/-!
An abstract application has a view of its schema and a view of each
population. The detail view uses exactly the controls of the existing
admissibility theorem, restricted to a caller who can read. The hierarchy
can be traversed as a stack or opened side by side.

The construction is mathematical. It does not grant access, assign URLs
to relational controls or choose the toolkit that will draw a region.
-/
namespace Core.Surface
open Admissibility (Control allLinks AdmAll)
open Layout

abbrev Design := List Verbalization.Obj

/-- The two ways to expose the same context. The stack retains its ancestors.
The action region shares the entity's detail screen in either mode. -/
inductive Mode where | stack | split
deriving DecidableEq

inductive Region where | resources | instances | detail | actions
deriving DecidableEq

def panes : Mode → List (List Region)
  | .stack => [[.resources], [.instances], [.detail, .actions]]
  | .split => [[.resources, .instances], [.detail, .actions]]

/-- A link to a related resource and a state transition have different
purposes even where a platform draws both with the same widget. -/
def region : Control → Region
  | .relational _ => .detail
  | .transition _ => .actions

structure Request where
  machine : Machine
  caller : String
  entity : String
  mode : Mode
  profile : Profile
  width : Nat
  measure : Control → Nat

/-- The same grant and status projection used by the app's control map. -/
def schema (q : Request) (M : List Fact) :=
  admSchema q.machine (!(designRows M).isEmpty) M

def offers (ds : Design) (M : List Fact) (q : Request) : List Control :=
  if mayRead q.caller M then
    allLinks (schema q M) (appPop q.machine M) (relsOf ds) (typesIn q.machine.instOf M)
      readOp q.caller q.entity
  else []

def admissible (ds : Design) (M : List Fact) (q : Request) :=
  AdmAll (schema q M) (appPop q.machine M) (relsOf ds) (typesIn q.machine.instOf M)
    readOp q.entity q.caller

/-- Entity identities are the elements of the instance population of
a collection. Repeated roles of one instance do not create more entries. -/
def instances (M : List Fact) (q : Request) (ty : Verbalization.Words) : List String :=
  if mayRead q.caller M then
    (appPop q.machine M).holds.filter fun e => (typesIn q.machine.instOf M e).contains (nounName ty)
  else []

structure View where
  roots : List Verbalization.Words
  entries : Verbalization.Words → List String
  selected : Option String
  context : List (List Region)
  rows : List (Placed Control)

/-- The diagram is structural. Only an authorized read exposes a population. -/
def present (ds : Design) (M : List Fact) (q : Request) : View where
  roots := if mayRead q.caller M then SchemaView.collections ds else []
  entries := instances M q
  selected := if mayRead q.caller M && (appPop q.machine M).holds.contains q.entity
    then some q.entity else none
  context := panes q.mode
  rows := flow q.profile q.width q.measure 0 (offers ds M q)

def shown (v : View) (k : Control) : Prop :=
  region k ∈ v.context.flatten ∧ k ∈ v.rows.map Placed.item

/-- The candidate population includes the facts supplied by derivations.
The acceptance test is the one in createWSpec. -/
def candidate (ds : Design) (P I : List Fact) :=
  let S := schemaOf ds
  modelSpec S (entered S.lv (P ++ I))

def step (ds : Design) (P I : List Fact) : List Fact × Bool :=
  let closed := candidate ds P I
  if validSpec (schemaOf ds) closed then (closed, true) else (P, false)

def display (ds : Design) (P I : List Fact) (q : Request) : View :=
  present ds (step ds P I).1 q

def presentable (ds : Design) (M : List Fact) (q : Request) (v : View) : Prop :=
  (∀ t, t ∈ v.roots ↔ mayRead q.caller M = true ∧ ∃ s, (t, 0, s) ∈ SchemaView.ranking ds) ∧
  (∀ t e, e ∈ v.entries t ↔ mayRead q.caller M = true ∧ e ∈ (appPop q.machine M).holds ∧
    nounName t ∈ typesIn q.machine.instOf M e) ∧
  (v.selected = some q.entity ↔ mayRead q.caller M = true ∧ q.entity ∈ (appPop q.machine M).holds) ∧
  v.context.flatten = [.resources, .instances, .detail, .actions] ∧
  (∀ k, shown v k ↔ mayRead q.caller M = true ∧ admissible ds M q k) ∧
  v.rows.map Placed.item = offers ds M q ∧
  Layout.Fits q.profile q.width 0 (extent q.profile q.measure (offers ds M q)) q.measure v.rows

theorem visible (ds : Design) (M : List Fact) (q : Request) (k : Control) :
    shown (present ds M q) k ↔ mayRead q.caller M = true ∧ admissible ds M q k := by
  have reach : region k ∈ (panes q.mode).flatten := by
    cases q.mode <;> cases k <;> simp [region, panes]
  simp only [shown, present, reach, true_and, recover, offers, admissible]
  cases mayRead q.caller M <;> simp [Admissibility.allLinks_iff_adm]

theorem generate (ds : Design) (M : List Fact) (q : Request) (hw : q.profile.hit ≤ q.width) :
    presentable ds M q (present ds M q) := by
  refine ⟨?_, ?_, ?_, ?_, visible ds M q, recover .., ?_⟩
  · intro t
    simp only [present]
    cases mayRead q.caller M <;> simp [(SchemaView.correct ds).initial]
  · intro t e
    simp only [present, instances]
    cases mayRead q.caller M <;> simp
  · simp [present]
  · change (panes q.mode).flatten = _
    cases q.mode <;> rfl
  · simpa [present] using (Layout.fits q.profile q.width q.measure 0 (offers ds M q) hw).1

/-- Changing measurement, form factor and width may change every rectangle.
The caller's selection and the ordered control trace stay the same. -/
theorem adapt (ds : Design) (M : List Fact) (q : Request) (p : Profile) w m mode :
    let a := present ds M q
    let b := present ds M { q with profile := p, width := w, measure := m, mode := mode }
    a.selected = b.selected ∧ a.rows.map Placed.item = b.rows.map Placed.item ∧
      ∀ k, shown a k ↔ shown b k := by
  dsimp only
  refine ⟨rfl, ?_, fun k => ?_⟩
  · simp only [present, recover]; rfl
  · rw [visible, visible]
    rfl

/-- A read has no field scope. A command looks up each role under its own
caller, resource and transition, in the order specified by the offer. -/
structure Scope where
  caller : String
  path : List String
  transition : String
deriving DecidableEq

abbrev Draft := Scope → String → Option String

def collect (d : Draft) (s : Scope) (keys : List String) : Option (List (String × String)) :=
  keys.mapM fun k => (d s k).map (k, ·)

theorem isolated (d d' : Draft) (s : Scope) (keys : List String)
    (h : ∀ k ∈ keys, d s k = d' s k) : collect d s keys = collect d' s keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [collect, List.mapM_cons] at *
    rw [h k (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem supplied (d : Draft) (s : Scope) (keys : List String) (f : String → String)
    (h : ∀ k ∈ keys, d s k = some (f k)) :
    collect d s keys = some (keys.map fun k => (k, f k)) := by
  exact mapM_some _ _ keys (fun k hk => by simp [h k hk])

theorem missing (d : Draft) (s : Scope) (keys : List String) (k : String)
    (hk : k ∈ keys) (hm : d s k = none) : collect d s keys = none := by
  induction keys with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · simp [collect, List.mapM_cons, hm]
    · specialize ih h
      simp only [collect, List.mapM_cons] at *
      cases d s x <;> simp [ih]

/-- Complete designs replay to the same view, including all field identities.
Applications also expose a design for each later population, under the
same width condition. No renderer registration is needed to construct it. -/
structure Correct : Prop where
  application : ∀ ds M q, q.profile.hit ≤ q.width → presentable ds M q (present ds M q)
  replay : ∀ S ds, DesignReadings.audit S ds = [] → ∀ q,
    (DesignReadings.replay S ds).map (fun os => present os (factsOf os) q) =
      some (present ds (factsOf ds) q)
  resize : ∀ ds M q p w m mode,
    let a := present ds M q
    let b := present ds M { q with profile := p, width := w, measure := m, mode := mode }
    a.selected = b.selected ∧ a.rows.map Placed.item = b.rows.map Placed.item ∧
      ∀ k, shown a k ↔ shown b k
  scope : ∀ d d' s keys, (∀ k ∈ keys, d s k = d' s k) → collect d s keys = collect d' s keys
  order : ∀ d s keys (f : String → String), (∀ k ∈ keys, d s k = some (f k)) →
    collect d s keys = some (keys.map fun k => (k, f k))
  required : ∀ d s keys k, k ∈ keys → d s k = none → collect d s keys = none

theorem correct : Correct where
  application := generate
  replay S ds h q := DesignReadings.project S ds h (fun os => present os (factsOf os) q)
  resize := adapt
  scope := isolated
  order := supplied
  required := missing

end Core.Surface
