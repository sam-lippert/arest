import LambdaHost.Core.VisibilityProof
import LambdaHost.Core.ViewCorrespondence
import LambdaHost.Core.ControlReadings
import LambdaHost.Core.FrameBindings
import LambdaHost.Core.FrameIndex
import LambdaHost.Core.GridArrangement
import LambdaHost.Core.AutoPlacement
import LambdaHost.Core.GridProtocol
import LambdaHost.Core.PaneInteraction
import LambdaHost.Core.PaneProgram
import LambdaHost.Core.GridSizing
import LambdaHost.Core.FieldDesign
import LambdaHost.Core.ScreenDelta
import LambdaHost.Core.ScreenDeadline
import LambdaHost.Core.WatchPlan
import LambdaHost.Core.MachineReadBounds
import LambdaHost.Core.CrudProof
import LambdaHost.Core.KeyedRuns

/-!
An application's abstract display starts from its own readings. A refused
write shows the prior population. A commit shows the complete population
including the facts the derivations supplied. Both choices have a schema
diagram, hierarchy, instance lists, selection and caller-specific controls.
The registered host is needed to realize widgets, not to choose the model.
-/
namespace Core.Surface
open Mu Algebra

/-- A presentation obligation on the actual resulting population. -/
def Valid (ds : Design) (P I : List Fact) (q : Request) (v : View) : Prop :=
  SchemaView.Valid ds ∧ presentable ds (step ds P I).1 q v

/-- The same readings suffice for a proposed view of either outcome of a
write. Read back both the design and the conditions on its presentation.
The view under test is independent of the generator. -/
def Readable : Prop :=
  ∀ S (x : English.Context), DesignReadings.audit S x.design = [] → ∀ v,
    (∃ ds, DesignReadings.replay S x.design = some ds ∧
      English.accepts { x with design := ds, population := (step ds x.population x.input).1 }
        v (English.contract.map English.say)) ↔
    Valid x.design x.population x.input x.request v

theorem readable : Readable := by
  intro S x h v
  rw [((DesignReadings.audit_iff S x.design).mp h).1]
  simp only [Option.some.injEq, exists_eq_left', English.characterizes, Valid]

/-- Use the same acceptance, arithmetic and aggregate hypotheses as
createW_lambda. P and I may also be the empty population and factsOf ds. -/
def FromDesign (reg : Reg) : Prop :=
  ∀ Sg ds P I q,
    let S := schemaOf ds
    let seed := entered S.lv (P ++ I)
    let answer := step ds P I
    DesignReadings.audit Sg ds = [] → WF S → PosOn S.mcPos (P ++ I) →
    VerdictsFit S (modelSpec S seed) → answersSpec S seed = true → q.profile.hit ≤ q.width →
    Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV =
      some (Obj.q [popObj answer.1, tv answer.2]).toV ∧
    Valid ds P I q (display ds P I q) ∧
    (answer.2 = false → display ds P I q = present ds P q) ∧
    (answer.2 = true → display ds P I q = present ds (modelSpec S seed) q) ∧
    (DesignReadings.replay Sg ds).map (fun os => display os P I q) = some (display ds P I q)

theorem fromDesign (reg : Reg) : FromDesign reg := by
  intro Sg ds P I q S seed answer audit wf pos fit aggregates width
  refine ⟨?_, ⟨SchemaView.correct ds, generate ds _ q width⟩, ?_, ?_,
    DesignReadings.project Sg ds audit (fun os => display os P I q)⟩
  · rw [createW_lambda reg S wf P I pos fit aggregates]
    change some (if validSpec S (candidate ds P I) then Obj.q [popObj (candidate ds P I), T]
      else Obj.q [popObj P, F]).toV = _
    cases h : validSpec (schemaOf ds) (candidate ds P I) <;>
      simp [answer, step, h, tv]
  · unfold display
    dsimp only [answer, step]
    split <;> simp
  · change answer.2 = true → display ds P I q = present ds (candidate ds P I) q
    dsimp only [answer, display, step]
    split <;> simp

/-- For every design, including one still under inspection, every row
visible to the caller corresponds to an authorized and admissible control.
This is exactly the abstract transition trace used by Core.navigate. -/
theorem transitions (ds : Design) (M : List Fact) (q : Request) (l : String) :
    shown (present ds M q) (.transition l) ↔
      l ∈ navigate q.machine (!(designRows M).isEmpty) M q.caller q.entity := by
  rw [visible]
  change (mayRead q.caller M = true ∧
    Admissibility.Adm (schema q M) (appPop q.machine M) q.entity q.caller l) ↔ _
  rw [← Admissibility.links_iff_adm, links_appPop]
  unfold navigate schema
  cases mayRead q.caller M <;> simp

/-- Pairing is checked separately, at the effect boundary. A missing
layout engine matters even when there are no content controls. -/
def missingBindings (engine : String) (rows : List Serve.Frames.Row) (registered : List String) :=
  (engine :: "render:listview" :: rows.map (fun r => "render:" ++ r.1)).filter
    (fun name => !registered.contains name)

theorem paired (engine : String) (rows : List Serve.Frames.Row) (registered : List String) :
    missingBindings engine rows registered = [] ↔ engine ∈ registered ∧ "render:listview" ∈ registered ∧
      ∀ row ∈ rows, "render:" ++ row.1 ∈ registered := by
  simp [missingBindings, List.filter_eq_nil_iff]
  intro _ _
  exact ⟨fun h a b hab => h _ a b hab rfl, fun h _ a b hab eq => eq ▸ h a b hab⟩

open Serve.Frames in
/-- Project a placed control back to its complete unplaced row. A malformed
row has no projection, even if its first element happens to name a widget. -/
def unplace : Obj → Option Row
  | .q [.a kind, .n _, .n _, .n _, .n _, props] => some (kind, props)
  | _ => none

open Serve.Frames in
/-- Placement preserves the complete members, including any noninteractive
rows between commands. Given any interpretation of the rows, agreement
with the design after placement is equivalent to agreement before it.
This isolates the remaining resource-to-control correspondence obligation. -/
def PreservesDesign (reg : Reg) : Prop :=
  ∀ {defs : Defs}, DedupDefs defs → CoreDefs defs → defs["theta:zip"]? = some L.«theta:zip» →
  ∀ (ds : Design) P I q (p : Layout.Profile) (w : Nat) (path : Obj) (rs : List Row),
    2 * p.inset ≤ w → w < 2^63 → rs.length < 2^63 - 1 → p.pitch 0 * rs.length < 2^63 →
    ∃ output : List Obj,
      Den defs reg (placeRows p).toV (Obj.q [.n w, path, .q (rs.map fun r => .q [.a r.1,r.2])]).toV =
        some (Obj.q output).toV ∧
      output.mapM unplace = some rs ∧
      ∀ interpret : Row → Option Admissibility.Control,
        (output.filterMap (fun r => (unplace r).bind interpret) =
            (display ds P I q).rows.map Layout.Placed.item ↔
          rs.filterMap interpret = offers ds (step ds P I).1 q)

open Serve.Frames in
theorem preservesDesign (reg : Reg) : PreservesDesign reg := by
  intro defs hd hc hz ds P I q p w path rs hw hw' hr ht
  let placed := Layout.flow p (w - 2 * p.inset) (fun _ => 0) 0 rs
  have kept : placed.map Layout.Placed.item = rs := Layout.recover ..
  refine ⟨placed.map wire, indexCorrect reg hd hc hz p w path rs hw hw' hr ht, ?_, ?_⟩
  · rw [List.mapM_map, mapM_some (unplace ∘ wire) Layout.Placed.item placed (fun r _ => rfl), kept]
  · intro interpret
    have trace : (display ds P I q).rows.map Layout.Placed.item = offers ds (step ds P I).1 q :=
      Layout.recover ..
    rw [trace, List.filterMap_map]
    have same : placed.filterMap (interpret ∘ Layout.Placed.item) = rs.filterMap interpret := by
      rw [← List.filterMap_map, kept]
    exact iff_of_eq (congrArg (· = offers ds (step ds P I).1 q) same)

open PaneInteraction ScreenDelta Serve.Frames in
/-- Follow a selected entry through a write and redraw. The target supplies
observations, not the admissibility decision. A projection must read the
chosen address with the caller's authority. Its interpretation obligation
is stated on the *unplaced* controls so it cannot assume the conclusion
about the actual emitted rectangles. -/
def Redraw (reg : Reg) : Prop :=
  ∀ Sg ds P I h allow cell part stack (query : Option Entry → Core.Surface.Request)
    (project : Option Entry → Projection Screen) (changes : Option (List Fact)),
    let selected := PaneProgram.visible (select h allow cell part) stack
    let q := query selected
    let a := project selected
    let S := schemaOf ds
    let seed := entered S.lv (P ++ I)
    let answer := step ds P I
    let target := a.view answer.1
    ∀ [Decidable (revisit a P changes)],
    DesignReadings.audit Sg ds = [] → WF S → PosOn S.mcPos (P ++ I) →
    VerdictsFit S (modelSpec S seed) → answersSpec S seed = true → q.profile.hit ≤ q.width →
    Covered P answer.1 changes → q.profile.pitch 0 * target.length < 2^63 →
    Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV =
      some (Obj.q [popObj answer.1, tv answer.2]).toV ∧
    Valid ds P I q (display ds P I q) ∧
    (∀ l, shown (display ds P I q) (.transition l) ↔
      l ∈ Core.navigate q.machine (!(designRows answer.1).isEmpty) answer.1 q.caller q.entity) ∧
    let old := a.view P
    let edits := delta old (refresh a P answer.1 changes)
    applyEdits old edits = some target ∧
    (answer.2 = false → target = old) ∧
    ∃ output, placeEdits q.profile q.width old edits = some output ∧
      output.mapM unplace = some (target.map Prod.snd)

open ScreenDelta Serve.Frames in
theorem redraw (reg : Reg) : Redraw reg := by
  intro Sg ds P I h allow cell part stack query project changes selected q a S seed answer target
    decision audit wf pos fit valid width covers bound
  obtain ⟨write, view, _⟩ := fromDesign reg Sg ds P I q audit wf pos fit valid width
  refine ⟨write, view, transitions ds answer.1 q, ?_⟩
  dsimp only
  rw [refresh_eq a P answer.1 changes covers]
  refine ⟨reconstruct .., ?_, _, placed q.profile q.width _ target bound, ?_⟩
  · intro refused
    change a.view (step ds P I).1 = a.view P
    change (step ds P I).2 = false at refused
    cases ok : validSpec (schemaOf ds) (candidate ds P I) <;> simp [step, ok] at refused ⊢
  · let rs := Layout.flow q.profile q.width (fun _ => 0) 0 (target.map Prod.snd)
    rw [List.mapM_map, mapM_some (unplace ∘ wire) Layout.Placed.item rs (fun r _ => rfl)]
    exact congrArg some (Layout.recover ..)

end Core.Surface

namespace Core
open Mu Algebra

/-- Design, presentation and the proof of the corresponding placement program.
Registration is an explicit condition on the host. The layout and interpretation
of the abstract controls are defined even when the host has no display. -/
structure PresentedFromFacts (reg : Reg) : Prop where
  readings : DesignReadings.Correct
  diagram : SchemaView.Correct
  controls : ControlReadings.Correct
  geometry : Layout.Correct
  tracks : GridTracks.Correct
  arrangement : GridArrangement.Correct
  automatic : AutoPlacement.Correct
  measurement : GridProtocol.Correct
  interaction : PaneInteraction.Correct
  controller : PaneProgram.Correct
  sizing : GridSizing.Correct
  fields : FieldDesign.Correct
  refresh : ScreenDelta.Correct
  subscriptions : WatchPlan.Correct
  preferences : SurfacePlan.Correct
  membership : MembershipImpact.Correct
  membershipScope : MembershipImpact.SliceCorrect
  machineReads : MachineReads.Correct
  observed : Observe.Correct
  operations : CrudProof.Correct
  views : Surface.Correct
  english : Surface.English.Correct
  visibilityProof : Surface.English.Visibility.Correct
  viewCorrespondence : Surface.English.ViewCorrespondence.Correct
  readable : Surface.Readable
  execution : Surface.FromDesign reg
  redraw : Surface.Redraw reg
  timing : Deadline.Uefi.Screen.Sound reg
  realization : Surface.PreservesDesign reg
  trace : ∀ ds M q l, Surface.shown (Surface.present ds M q) (.transition l) ↔
    l ∈ navigate q.machine (!(designRows M).isEmpty) M q.caller q.entity
  binding : Serve.Frames.Bindings
  placement : Serve.Frames.Placement
  emitted : Serve.Frames.IndexCorrect
  pairing : ∀ engine rows registered, Surface.missingBindings engine rows registered = [] ↔
    engine ∈ registered ∧ "render:listview" ∈ registered ∧ ∀ row ∈ rows, "render:" ++ row.1 ∈ registered

theorem presentedFromFacts (reg : Reg) : PresentedFromFacts reg :=
  ⟨DesignReadings.correct, SchemaView.correct, ControlReadings.correct, Layout.correct, GridTracks.correct,
    GridArrangement.correct, AutoPlacement.correct, GridProtocol.correct, PaneInteraction.correct,
    PaneProgram.correct, GridSizing.correct, FieldDesign.correct, ScreenDelta.correct, WatchPlan.correct, SurfacePlan.correct,
    MembershipImpact.correct, MembershipImpact.sliceCorrect, MachineReads.correct, Observe.correct,
    CrudProof.correct, Surface.correct,
    Surface.English.correct, Surface.English.Visibility.correct, Surface.English.ViewCorrespondence.correct,
    Surface.readable, Surface.fromDesign reg, Surface.redraw reg, Deadline.Uefi.Screen.sound reg,
    Surface.preservesDesign reg, Surface.transitions,
    Serve.Frames.bindings,
    Serve.Frames.placement, Serve.Frames.indexCorrect, Surface.paired⟩

end Core
