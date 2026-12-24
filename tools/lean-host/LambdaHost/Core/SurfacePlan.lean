import LambdaHost.Core.Rebuild

/-! What an app says of its panes, and the facts a field's control is read from. An app is written against abstract
controls and a platform pairs each with its own (iFactr, IPairable), so nothing here names a platform. -/
namespace Core.SurfacePlan

/-- Whether an app has a detail pane (iFactr, iApp.FormFactor). -/
def formFactor := "AppHasFormFactor"

def relations := [formFactor]

/-- The interface a control implements, the key it is submitted under, and the members that interface has. -/
def controls := ["AbstractControlImplementsInterface", "AbstractControlHasSubmitKey",
  "TextBoxHasPlaceholder", "TextBoxHasExpression", "TextBoxHasKeyboardType", "TextBoxHasTextAlignment",
  "TextBoxHasTextCompletion", "PasswordBoxHasPlaceholder", "PasswordBoxHasExpression", "PasswordBoxHasKeyboardType",
  "TextAreaHasPlaceholder", "TextAreaHasExpression", "TextAreaHasKeyboardType", "TextAreaHasTextAlignment",
  "TextAreaHasTextCompletion", "SliderHasMinValue", "SliderHasMaxValue"]

def fields := ["ObjectTypeHasConceptualDataType", "ObjectTypeHasFormat", "FormatIsBuiltOnConceptualDataType",
  "ConceptualDataTypeHasJSONType", "ConceptualDataTypeHasJSONFormat", "FormatHasJSONFormat",
  "FormatHasPattern"] ++ controls

structure Plan where
  factor : String := ""

/-- Without a detail pane, what would be in it is shown in the master pane. -/
def Plan.single (p : Plan) := p.factor == "fullscreen"

def Plan.style (p : Plan) : Obj :=
  if p.factor.isEmpty then .q [] else .q [.q [.a "FormFactor", .a p.factor]]

/-- The form factor the population says. Where it says two, it says none of the app that is built, which is then a split
view as one that says none is. -/
def resolve (p : List Fact) : Plan :=
  match (((p.filter fun f => relations.contains f.1).mergeSort Bootstrap.leRow).filterMap (·.2[1]?)).eraseDups with
  | [s] => ⟨s⟩
  | _ => {}

structure Correct : Prop where
  independent : ∀ p q, List.Perm p q → resolve p = resolve q
  absent : ∀ p : List Fact, (∀ f ∈ p, f.1 ≠ formFactor) → resolve p = {}
  widths : ∀ p : List Fact, (∀ f ∈ p, f.1 ≠ formFactor) → (resolve p).single = false

private theorem none_said {p : List Fact} (h : ∀ f ∈ p, f.1 ≠ formFactor) : resolve p = {} := by
  have e : (p.filter fun f => relations.contains f.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    simpa [relations] using h f hf
  unfold resolve
  rw [e]
  simp

theorem correct : Correct where
  independent := by
    intro p q h
    unfold resolve
    rw [Bootstrap.sorted_perm (h.filter _)]
  absent _ := none_said
  widths p h := by rw [none_said h]; rfl

end Core.SurfacePlan
