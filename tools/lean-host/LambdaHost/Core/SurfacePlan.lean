import LambdaHost.Core.Rebuild
import LambdaHost.Core.Layout

/-! Static presentation facts for the generated resource browser.
An application without a declared surface inherits the host's pane count.
Only the cross-platform decisions are compiled into the application. -/
namespace Core.SurfacePlan

def relations := ["MonoViewIsForAppRole", "MonoViewHasDefaultPaneMode",
  "MonoViewHasDefaultDensityScale", "MonoViewHasDefaultInteractionMode",
  "MonoViewHasDefaultA11yProfile", "PanePreferenceIsForAppRole",
  "PanePreferenceHasPaneMode", "PanePreferenceHasOverrideSource",
  "DensityScaleHasRowPixels", "InteractionModeImpliesMinimumHitTargetSize",
  "A11yProfilePinsDensityScale", "RegionBelongsToMonoView", "RegionHasRegionRole",
  "RegionHasRegionSlot", "RegionIsVisibleInPaneMode"]

def fields := ["ObjectTypeHasConceptualDataType", "ObjectTypeHasFormat", "FormatIsBuiltOnConceptualDataType",
  "ConceptualDataTypeHasJSONType", "ConceptualDataTypeHasJSONFormat", "FormatHasJSONFormat",
  "FormatHasPattern", "ControlHasSubmitKey", "SliderHasMinValue", "SliderHasMaxValue",
  "TextBoxHasKeyboardType", "TextBoxHasTextCompletion", "TextBoxHasTextAlignment",
  "TextBoxHasPlaceholder", "TextBoxHasExpression"]

structure Plan where
  mode : String := ""
  profile : Layout.Profile := ⟨8,8,52,24⟩
  style : Obj := .q []

def Plan.single (p : Plan) := ["single-pane","stack"].contains p.mode

private def values (facts : List Fact) (k x : String) (reverse := false) :=
  (facts.filterMap fun (key, row) => do
    guard (key == k && !x.isEmpty)
    let [a,b] := row | none
    let (source,destination) := if reverse then (b,a) else (a,b)
    guard (source == x)
    return destination).eraseDups

private def one (xs : List String) := match xs with | [x] => x | _ => ""

private def pixels (v : String) (fallback : Nat) :=
  match v.toNat? with
  | some n => if 0 < n && n ≤ 65535 then n else fallback
  | _ => fallback

def priorities := ["platform-policy","user","derived","app-default"]

/-- A conflict at the winning priority falls back to the view default.
Repeated presentations of a single fact do not constitute a conflict. -/
private def build (facts : List Fact) (role : String) : Plan :=
  let get := fun k x => one (values facts k x)
  let view := one (values facts "MonoViewIsForAppRole" role true)
  let prefs := values facts "PanePreferenceIsForAppRole" role true
  let candidates := priorities.findSome? fun source =>
    let matchesSource := prefs.filter fun p => get "PanePreferenceHasOverrideSource" p == source
    if matchesSource.isEmpty then none else
      some (one ((matchesSource.map (get "PanePreferenceHasPaneMode")).eraseDups))
  let pick := (candidates.getD "")
  let mode := if pick.isEmpty then get "MonoViewHasDefaultPaneMode" view else pick
  let a11y := get "MonoViewHasDefaultA11yProfile" view
  let pinned := get "A11yProfilePinsDensityScale" a11y
  let density := if pinned.isEmpty then get "MonoViewHasDefaultDensityScale" view else pinned
  let interaction := get "MonoViewHasDefaultInteractionMode" view
  let row := pixels (get "DensityScaleHasRowPixels" density) 52
  let hit := pixels (get "InteractionModeImpliesMinimumHitTargetSize" interaction) 24
  let regions := (values facts "RegionBelongsToMonoView" view true).filterMap fun r => do
    guard ((values facts "RegionIsVisibleInPaneMode" r).contains mode)
    return Obj.q [.a r, .a (get "RegionHasRegionSlot" r), .a (get "RegionHasRegionRole" r)]
  let prop := fun k x => Obj.q [.a k, .a x]
  if view.isEmpty && mode.isEmpty then {} else
    { mode, profile := ⟨8,8,row,hit⟩
      style := .q [prop "MonoView" view, prop "PaneMode" mode, prop "DensityScale" density,
        prop "InteractionMode" interaction, prop "A11yProfile" a11y, .q [.a "Regions",.q regions]] }

def resolve (p : List Fact) (role := "hateoas-browser") : Plan :=
  match (p.filter fun f => relations.contains f.1).mergeSort Bootstrap.leRow with
  | [] => {}
  | rows => build rows role

structure Correct : Prop where
  independent : ∀ p q role, List.Perm p q → resolve p role = resolve q role
  target : ∀ p role, (resolve p role).profile.hit ≤ (resolve p role).profile.height 0
  absent : ∀ role, resolve [] role = {}

theorem correct : Correct where
  independent := by
    intro p q role h
    unfold resolve
    rw [Bootstrap.sorted_perm (h.filter _)]
  target := by intros; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  absent := by intro; simp [resolve]

end Core.SurfacePlan

