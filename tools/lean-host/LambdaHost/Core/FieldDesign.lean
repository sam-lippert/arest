import LambdaHost.Core.FP
import LambdaHost.Core.Indexed

/-!
Field design for one offered command. Conceptual types and format refinements
come from the metamodel. An abstract control, if specified, is identified by its
declared submit key, and the interface it implements names the widget. Neither a
caption nor the spelling of a predicate decides which keyboard to request. Role order matters only after the server has
filtered the fields for the caller.
-/
namespace Core.FieldDesign

inductive Widget where
  | text | multiline | password | date | time | choices | toggle | slider
  deriving DecidableEq

def Widget.name : Widget → String
  | .text => "textbox"
  | .multiline => "textarea"
  | .password => "passwordbox"
  | .date => "datepicker"
  | .time => "timepicker"
  | .choices => "selectlist"
  | .toggle => "switch"
  | .slider => "slider"

def Widget.property : Widget → String
  | .password => "Password"
  | .date => "Date"
  | .time => "Time"
  | .choices => "SelectedItem"
  | .toggle | .slider => "Value"
  | .text | .multiline => "Text"

/-- The object type a control of this widget is an instance of, whose facts give it the members of its interface. -/
def Widget.type : Widget → String
  | .text => "TextBox"
  | .multiline => "TextArea"
  | .password => "PasswordBox"
  | .slider => "Slider"
  | _ => ""

def Widget.acceptsFocus : Widget → Bool
  | .text | .multiline | .password => true
  | _ => false

def Widget.handlesReturn : Widget → Bool
  | .text | .password => true
  | _ => false

structure Design where
  widget : Widget
  items : List String := []
  keyboard : String := "alphanumeric"
  completion : String := "disabled"
  placeholder : String := ""
  expression : String := ""
  conceptual : String := ""
  jsonType : String := ""
  jsonFormat : String := ""
  format : String := ""
  alignment : String := ""
  minimum : String := ""
  maximum : String := ""

/-- A functional fact may be repeated. Conflicting evidence cannot choose a
field property by whichever row happened to arrive first. -/
private def unique (facts : List Fact) (relation key : String) (reverse := false) : String :=
  if key.isEmpty then "" else
  let values := facts.filterMap fun (k, row) => do
    guard (relation == k)
    let [x, y] := row | none
    let (a, b) := if reverse then (y, x) else (x, y)
    guard (a == key)
    return b
  match values.eraseDups with
  | [s] => s
  | _ => ""

private def fallback (s defaultValue : String) := if s.isEmpty then defaultValue else s

def choices (facts : List Fact) (noun : String) : List String :=
  let literals := ofType facts ("VC " ++ noun)
  (literals.filterMap fun row => match row with | [v] => some v | _ => none).eraseDups

private def keyboardFor (jsonType jsonFormat : String) : String :=
  match jsonFormat with
  | "email" => "email"
  | "uri" | "url" => "url"
  | "phone" | "tel" => "phone"
  | _ => match jsonType with
    | "integer" => "number"
    | "number" => "decimal"
    | _ => "alphanumeric"

/-- What the readings say of the control, each once and in one order. -/
private def every (facts : List Fact) (relation key : String) : List String :=
  if key.isEmpty then [] else
  ((facts.filterMap fun (k, row) => do
    guard (relation == k)
    let [x, y] := row | none
    guard (x == key)
    return y).eraseDups).mergeSort

/-- The references of the submitted role and its control have distinct
identities. A control that implements an interface is drawn by it where the
role can be entered so, and a role with no control has the widget its type
asks for. A format refines the JSON format of its declared base. A unary
fact is asserted with T and withdrawn with a blank. A value role with a
Boolean representation can have a different literal vocabulary. -/
def designBy (all : String → List Fact) (mine : String → String → List Fact) (noun : String) (flag := false)
    (submitKey := "") : Design :=
  let one := fun relation key => unique (mine relation key) relation key
  let fmt := one "ObjectTypeHasFormat" noun
  let base := fallback (one "FormatIsBuiltOnConceptualDataType" fmt)
    (one "ObjectTypeHasConceptualDataType" noun)
  let jt := one "ConceptualDataTypeHasJSONType" base
  let jf := fallback (one "FormatHasJSONFormat" fmt) (one "ConceptualDataTypeHasJSONFormat" base)
  let control := unique (all "AbstractControlHasSubmitKey") "AbstractControlHasSubmitKey" submitKey true
  let interface := one "AbstractControlImplementsInterface" control
  let items := if flag then ["T"] else choices (all ("VC " ++ noun)) noun
  let lo := one "SliderHasMinValue" control
  let hi := one "SliderHasMaxValue" control
  let widget : Widget :=
    if flag then .toggle
    else if !items.isEmpty then .choices
    else if interface == "passwordbox" then .password
    else if interface == "slider" && !lo.isEmpty && !hi.isEmpty then .slider
    else if interface == "datepicker" || interface.isEmpty && jf == "date" then .date
    else if interface == "timepicker" || interface.isEmpty && jf == "time" then .time
    else if interface == "textarea" || interface.isEmpty && base == "largeText" then .multiline
    else .text
  let own := fun member => one (widget.type ++ "Has" ++ member) control
  let requested := own "KeyboardType"
  let completion := (every (mine (widget.type ++ "Has" ++ "TextCompletion") control) (widget.type ++ "Has" ++ "TextCompletion") control).filter
    ["offer-suggestions", "auto-capitalize"].contains
  let alignment := own "TextAlignment"
  { widget, items, conceptual := base, jsonType := jt, jsonFormat := jf, format := fmt
    keyboard := if ["alphanumeric", "pin", "symbolic", "email"].contains requested
      then requested else keyboardFor jt jf
    completion := fallback (" ".intercalate completion) "disabled"
    alignment := if ["left", "center", "right", "justified"].contains alignment then alignment else ""
    placeholder := own "Placeholder"
    expression := fallback (own "Expression") (one "FormatHasPattern" fmt)
    minimum := lo, maximum := hi }

/-- The design as the facts say it. -/
def design (facts : List Fact) (noun : String) (flag := false) (submitKey := "") : Design :=
  designBy (fun _ => facts) (fun _ _ => facts) noun flag submitKey

/-- Facts found by their fact type, and by it and what plays its first role, for the design of many fields. -/
structure Asked where
  types : Std.HashMap String (List Fact)
  things : Std.HashMap (String × String) (List Fact)

def asked (facts : List Fact) : Asked :=
  { types := byKey (·.1) facts, things := byKey (fun f => (f.1, f.2.headD "")) facts }

def Asked.design (a : Asked) (noun : String) (flag := false) (submitKey := "") : Design :=
  designBy (a.types.getD · []) (fun relation key => a.things.getD (relation, key) []) noun flag submitKey

private theorem picked {β : Type} (facts : List Fact) (p : Fact → Bool) (g : Fact → Option β)
    (h : ∀ f, p f = false → g f = none) : (facts.filter p).filterMap g = facts.filterMap g := by
  rw [List.filterMap_filter]
  congr 1
  funext f
  cases e : p f with
  | true => simp
  | false => simp [h f e]

private theorem unique_type (facts : List Fact) (relation key : String) (reverse : Bool) :
    unique (facts.filter (·.1 == relation)) relation key reverse = unique facts relation key reverse := by
  unfold unique
  rw [picked]
  rintro ⟨k, row⟩ no
  have ne : ¬ (relation == k) = true := by
    intro e
    simp_all
  simp [guard, ne]

private theorem unique_thing (facts : List Fact) (relation key : String) :
    unique (facts.filter fun f => (f.1, f.2.headD "") == (relation, key)) relation key = unique facts relation key := by
  unfold unique
  rw [picked]
  rintro ⟨k, row⟩ no
  by_cases e : relation = k
  · subst e
    match row with
    | [] | [_] | _ :: _ :: _ :: _ => simp [guard]
    | [x, y] =>
      have : ¬x = key := by simpa using no
      simp [guard, this]
  · simp [guard, e]

private theorem every_thing (facts : List Fact) (relation key : String) :
    every (facts.filter fun f => (f.1, f.2.headD "") == (relation, key)) relation key = every facts relation key := by
  unfold every
  rw [picked]
  rintro ⟨k, row⟩ no
  by_cases e : relation = k
  · subst e
    match row with
    | [] | [_] | _ :: _ :: _ :: _ => simp [guard]
    | [x, y] =>
      have : ¬x = key := by simpa using no
      simp [guard, this]
  · simp [guard, e]

private theorem choices_type (facts : List Fact) (noun : String) :
    choices (facts.filter (·.1 == "VC " ++ noun)) noun = choices facts noun := by
  unfold choices ofType
  rw [List.filter_filter]
  simp

/-- **A design whose facts are looked up is the one that all the facts say.** -/
theorem design_asked (facts : List Fact) (noun : String) (flag : Bool) (submitKey : String) :
    (asked facts).design noun flag submitKey = design facts noun flag submitKey := by
  unfold Asked.design asked design designBy
  simp (config := { zeta := false, zetaDelta := false }) only [byKey_get, unique_type, unique_thing, every_thing,
    choices_type]

private def attr (k v : String) : Obj := .q [.a k, .a v]

def properties (d : Design) : List Obj :=
  [attr "Control" d.widget.name, .q [.a "Items", .q (d.items.map Obj.a)],
    .q [.a "AcceptsFocus", tv d.widget.acceptsFocus],
    .q [.a "HandlesReturn", tv d.widget.handlesReturn],
    attr "KeyboardType" d.keyboard, attr "TextCompletion" d.completion,
    attr "Placeholder" d.placeholder, attr "Expression" d.expression,
    attr "ConceptualDataType" d.conceptual, attr "JSONType" d.jsonType,
    attr "JSONFormat" d.jsonFormat, attr "Format" d.format, attr "TextAlignment" d.alignment,
    attr "ValueProperty" d.widget.property, attr "MinValue" d.minimum, attr "MaxValue" d.maximum]

def wire (d : Design) : Obj := .q (properties d)

def descriptor (a : Asked) (noun : String) (flag := false) (submitKey := "") : Obj :=
  wire (a.design noun flag submitKey)

/-- What the design of a field says to those who show its value and do not ask for it: its control and the data type of its
values, as far as it has one. -/
def shown (a : Asked) (noun : String) (flag := false) (submitKey := "") : List Obj :=
  let d := a.design noun flag submitKey
  ([("Control", d.widget.name), ("ConceptualDataType", d.conceptual), ("JSONType", d.jsonType), ("JSONFormat", d.jsonFormat),
    ("Format", d.format), ("TextAlignment", d.alignment)].filter (·.2 != "")).map fun (k, v) => attr k v

/-- The design of a role that only the writer fills: one choice, which the form that is offered names. -/
def own (a : Asked) (noun : String) : Obj :=
  wire { a.design noun with widget := .choices, items := [] }

/-- Whether a value of this type is a moment, a date with its time. -/
def isMoment (a : Asked) (noun : String) : Bool := (a.design noun).jsonFormat == "date-time"

/-- Those of some object types whose values are moments. -/
def moments (facts : List Fact) (nouns : List String) : List String :=
  let read := asked facts
  (eraseDupsH nouns).filter (isMoment read)

/-- The design of a role that says when: left empty, it is the moment at which the fact is entered. -/
def moment (a : Asked) (noun : String) : Obj :=
  let d := a.design noun
  wire { d with placeholder := fallback d.placeholder "now" }

/-- The design of the id of an entity that the store numbers: left empty, it is the next number. -/
def counter (a : Asked) (noun : String) : Obj :=
  let d := a.design noun
  wire { d with placeholder := fallback d.placeholder "next number" }

private def atF (i : Nat) (f : Form) : Form := .comp (.sel i) f
private def valueAt (i : Nat) (f : Form) := atF 2 (atF i f)
private def literal (s : String) := Form.const (.a s)
private def emptyF (xs : Form) := Form.comp (.prim "null") xs
private def join (a b : Form) := Form.comp (.prim "concat") (.pair a b)

/-- Over a descriptor: whether its values are moments. -/
def momentF : Form := .comp (.prim "eq") (.pair (valueAt 11 (.prim "id")) (literal "date-time"))

/-- On ⟨descriptor, value⟩. Empty optional fields can be cleared. The
separate requiredness check rejects an empty required field. Expressions
are presentation hints. The writer still checks the full constraints. -/
def validValue : Form :=
  let items := valueAt 2 (.sel 1)
  let blank := Form.comp (.prim "eq") (.pair (.sel 2) (literal ""))
  .cond blank (.const T) (.cond (emptyF items) (.const T)
    (.comp (.prim "member") (.pair (.sel 2) items)))

def accepts (d : Design) (v : String) : Bool :=
  v == "" || d.items.isEmpty || d.items.any (fun item => v == item)

/-- A return on a single-line control advances to the immediate text
field in its fieldset, or submits when it is the final field of a command.
The empty next row marks the end. A multiline control keeps its newline. -/
def returnHints : Form :=
  let current := atF 2 (.sel 1)
  let next := atF 2 (.sel 2)
  let ordinary := Form.const (.q [.a "default", .a ""])
  .cond (valueAt 4 current)
    (.cond (emptyF (.sel 2)) (.const (.q [.a "go", .a ""]))
      (.cond (valueAt 3 next) (.pair (literal "next") (atF 1 (.sel 2))) ordinary)) ordinary

/-- Apply to the authorized sequence of ⟨submit key, descriptor⟩ rows.
The final command has a submit control. No hidden key can become a target. -/
def withReturns : Form :=
  let pair := Form.pair (.sel 1) returnHints
  let prop := fun k n => Form.pair (literal k) (atF n (.sel 2))
  let add := Form.pair (atF 1 (.sel 1)) (join (atF 2 (.sel 1))
    (listF [prop "KeyboardReturnType" 1, prop "NextField" 2]))
  let next := join (.prim "tl") (.const (.q [.q []]))
  let adjacent := Form.comp (.prim "theta:zip") (.pair (.prim "id") next)
  .cond (.prim "null") (.const (.q [])) (.comp (.alpha (.comp add pair)) adjacent)

/-- Appending focus metadata to a design cannot change its allowed values. -/
private theorem gate (d : Design) (extra : List Obj) (v : String) :
    evF validValue (.q [.q (properties d ++ extra), .a v]) = some (tv (accepts d v)) := by
  let x := Obj.q [.q (properties d ++ extra), .a v]
  let items := valueAt 2 (.sel 1)
  have blank : evF (.comp (.prim "eq") (.pair (.sel 2) (literal ""))) x = some (tv (v == "")) := by
    change prim "eq" (.q [.a v, .a ""]) = _
    rw [prim_eq]
    rfl
  have empty : evF (emptyF items) x = some (tv d.items.isEmpty) := by
    change prim "null" (.q (d.items.map Obj.a)) = _
    rw [prim_null]
    simp
  change evF validValue x = _
  unfold validValue
  cases hv : v == "" with
  | true =>
    rw [hv] at blank
    rw [evF_cond_T _ _ _ _ blank]
    simp [accepts, hv, tv, evF_const]
  | false =>
    rw [hv] at blank
    rw [evF_cond_F _ _ _ _ blank]
    cases hi : d.items.isEmpty with
    | true =>
      rw [hi] at empty
      rw [evF_cond_T _ _ _ _ empty]
      simp [accepts, hi, tv, evF_const]
    | false =>
      rw [hi] at empty
      rw [evF_cond_F _ _ _ _ empty]
      change prim "member" (.q [.a v, .q (d.items.map Obj.a)]) = _
      have atoms : ((Obj.a v).beq ∘ Obj.a) = fun x => v == x := by
        funext x
        rw [Function.comp_apply, Obj.beq]
      simp only [prim, List.any_map, atoms, accepts, hi, hv, Bool.false_or]

inductive Return where
  | ordinary
  | advance (key : String)
  | submit
  deriving DecidableEq

def Return.wire : Return → Obj
  | .ordinary => .q [.a "default", .a ""]
  | .advance key => .q [.a "next", .a key]
  | .submit => .q [.a "go", .a ""]

def returnKey (d : Design) (next : Option (String × Design)) : Return :=
  if d.widget.handlesReturn then
    match next with
    | none => .submit
    | some (k, other) => if other.widget.acceptsFocus then .advance k else .ordinary
  else .ordinary

def row (k : String) (d : Design) := Obj.q [.a k, wire d]

def adjacent (k : String) (d : Design) (next : Option (String × Design)) :=
  Obj.q [row k d, next.elim (.q []) (fun p => row p.1 p.2)]

private theorem keyboard (k : String) (d : Design) (next : Option (String × Design)) :
    evF returnHints (adjacent k d next) = some (returnKey d next).wire := by
  have current : evF (valueAt 4 (atF 2 (.sel 1))) (adjacent k d next) =
      some (tv d.widget.handlesReturn) := rfl
  unfold returnHints
  cases h : d.widget.handlesReturn with
  | false =>
    rw [h] at current
    rw [evF_cond_F _ _ _ _ current]
    simp [evF_const, returnKey, h, Return.wire]
  | true =>
    rw [h] at current
    rw [evF_cond_T _ _ _ _ current]
    cases next with
    | none =>
      rw [evF_cond_T _ _ _ _ (by rfl)]
      simp [evF_const, returnKey, h, Return.wire]
    | some p =>
      obtain ⟨id, other⟩ := p
      rw [evF_cond_F _ _ _ _ (by rfl)]
      have possible : evF (valueAt 3 (atF 2 (.sel 2))) (adjacent k d (some (id, other))) =
          some (tv other.widget.acceptsFocus) := rfl
      cases hn : other.widget.acceptsFocus with
      | true =>
        rw [hn] at possible
        rw [evF_cond_T _ _ _ _ possible]
        simp only [returnKey, h, hn, ite_true]
        rfl
      | false =>
        rw [hn] at possible
        rw [evF_cond_F _ _ _ _ possible]
        simp [evF_const, returnKey, h, hn, Return.wire]

structure Scope where
  caller : String
  path : List String
  group : String
  deriving DecidableEq

structure Owner where
  scope : Scope
  role : String
  deriving DecidableEq

structure Input where
  owner : Owner
  label : String
  submitKey : Option String
  enabled : Bool
  required : Bool
  spec : Design
  value : String

/-- Physical reuse cannot route an old change event into another binding. -/
def edit (sender : Owner) (value : String) (field : Input) : Input :=
  if sender = field.owner ∧ field.enabled then { field with value } else field

def bound (scope : Scope) (fields : List Input) : List Input :=
  fields.filter fun f => decide (f.owner.scope = scope) && f.submitKey.isSome

def parameter (f : Input) := f.submitKey.map fun k => (k, f.value)

/-- A validating subscriber may supply extra messages, including violations
from an expression validator. Requiredness and finite domains are pure. -/
def problems (extra : Input → List String) (f : Input) : List String :=
  (if f.required && f.value.isEmpty then ["A value is required."] else []) ++
  (if accepts f.spec f.value then [] else ["Choose one of the offered values."]) ++ extra f

def submit (scope : Scope) (fields : List Input) (extra : Input → List String) :
    Option (List (String × String)) :=
  let inputs := bound scope fields
  if inputs.all (fun f => (problems extra f).isEmpty) then some (inputs.filterMap parameter)
  else none

inductive Focus where
  | stay
  | focus (owner : Owner)
  | reveal (owner : Owner)
  | attempt (scope : Scope)
  deriving DecidableEq

/-- A list scrolls to an unrealized cell and retains the logical target.
Only the requested owner can receive focus on subsequent realization. -/
def respond (scope : Scope) (hasSubmit : Bool) (visible : Owner → Bool) : Return → Focus
  | .ordinary => .stay
  | .submit => if hasSubmit then .attempt scope else .stay
  | .advance k => if visible ⟨scope, k⟩ then .focus ⟨scope, k⟩ else .reveal ⟨scope, k⟩

def realize (pending : Focus) (field : Input) : Focus :=
  match pending with
  | .reveal owner =>
    if owner = field.owner ∧ field.enabled ∧ field.spec.widget.acceptsFocus then .focus owner
    else pending
  | _ => pending

inductive Instruction where | stacked | leading | trailing

structure Slot where
  row : Nat
  column : Nat
  span : Nat

structure Cell where
  input : Input
  title : Slot
  editor : Slot
  validation : Slot
  errors : List String

/-- A headered field has a logical validation row even when it contains
no messages. The instructor exchanges the header and control or stacks
them. The whole row remains available to the field's errors. -/
def arrange (how : Instruction) (extra : Input → List String) (f : Input) : Cell :=
  match how with
  | .stacked => ⟨f, ⟨0,0,2⟩, ⟨1,0,2⟩, ⟨2,0,2⟩, problems extra f⟩
  | .leading => ⟨f, ⟨0,1,1⟩, ⟨0,0,1⟩, ⟨1,0,2⟩, problems extra f⟩
  | .trailing => ⟨f, ⟨0,0,1⟩, ⟨0,1,1⟩, ⟨1,0,2⟩, problems extra f⟩

structure Correct : Prop where
  unary : ∀ facts n k, (design facts n true k).widget = .toggle ∧
    ∀ v, accepts (design facts n true k) v = true ↔ v = "" ∨ v = "T"
  enumerated : ∀ facts n k, choices facts n ≠ [] →
    (design facts n false k).widget = .choices ∧
    ∀ v, accepts (design facts n false k) v = true ↔ v = "" ∨ v ∈ choices facts n
  validation : ∀ d extra v, evF validValue (.q [.q (properties d ++ extra), .a v]) =
    some (tv (accepts d v))
  returns : ∀ k d next, evF returnHints (adjacent k d next) = some (returnKey d next).wire
  immediate : ∀ d next key, returnKey d next = .advance key ↔
    d.widget.handlesReturn = true ∧ ∃ other, next = some (key, other) ∧ other.widget.acceptsFocus = true
  last : ∀ d next, returnKey d next = .submit ↔ d.widget.handlesReturn = true ∧ next = none
  noSubmit : ∀ scope visible, respond scope false visible .submit = .stay
  deferred : ∀ scope hasSubmit visible k, visible ⟨scope, k⟩ = false →
    respond scope hasSubmit visible (.advance k) = .reveal ⟨scope, k⟩
  realization : ∀ owner f, realize (.reveal owner) f = .focus owner ↔
    owner = f.owner ∧ f.enabled = true ∧ f.spec.widget.acceptsFocus = true
  isolation : ∀ sender value f, sender ≠ f.owner ∨ f.enabled = false → edit sender value f = f
  enabled : ∀ value f, f.enabled = true → edit f.owner value f = { f with value }
  parameters : ∀ scope fields f, f ∈ bound scope fields ↔
    f ∈ fields ∧ f.owner.scope = scope ∧ f.submitKey.isSome = true
  valid : ∀ extra f, problems extra f = [] ↔
    (f.required = true → f.value ≠ "") ∧ accepts f.spec f.value = true ∧ extra f = []
  dispatch : ∀ scope fields extra values, submit scope fields extra = some values ↔
    (∀ f ∈ bound scope fields, problems extra f = []) ∧
      (bound scope fields).filterMap parameter = values
  layout : ∀ how extra f, let c := arrange how extra f
    c.input = f ∧ c.errors = problems extra f ∧ c.validation.span = 2 ∧
    c.title.row < c.validation.row ∧ c.editor.row < c.validation.row ∧
    (c.title.row ≠ c.editor.row ∨ c.title.column ≠ c.editor.column)
  independence : ∀ (how : Input → Instruction) extra fields scope,
    submit scope ((fields.map (fun f => arrange (how f) extra f)).map Cell.input) extra =
      submit scope fields extra

theorem correct : Correct := by
  constructor
  · intro facts n k
    refine ⟨rfl, ?_⟩
    intro v
    change ((v == "") || ["T"].isEmpty || ["T"].any (fun s => v == s)) = true ↔ _
    simp
  · intro facts n k h
    have nonempty : (choices facts n).isEmpty = false := by simp [h]
    constructor
    · simp [design, designBy, nonempty]
    · intro v
      change ((v == "") || (choices facts n).isEmpty || (choices facts n).any (fun s => v == s)) = true ↔ _
      simp [nonempty]
  · exact gate
  · exact keyboard
  · intro d next key
    cases next with
    | none => cases h : d.widget.handlesReturn <;> simp [returnKey, h]
    | some p =>
      obtain ⟨k, other⟩ := p
      cases h : d.widget.handlesReturn <;> cases hn : other.widget.acceptsFocus <;>
        simp [returnKey, h, hn]
      exact ⟨fun eq => ⟨other, ⟨eq, rfl⟩, hn⟩, fun ⟨_, ⟨eq, _⟩, _⟩ => eq⟩
  · intro d next
    cases next with
    | none => cases h : d.widget.handlesReturn <;> simp [returnKey, h]
    | some p =>
      obtain ⟨k, other⟩ := p
      cases h : d.widget.handlesReturn <;> cases hn : other.widget.acceptsFocus <;>
        simp [returnKey, h, hn]
  · intro scope visible; rfl
  · intro scope hasSubmit visible k h; simp [respond, h]
  · intro owner f; simp [realize]
  · intro sender value f h; rcases h with h | h <;> simp [edit, h]
  · intro value f h; simp [edit, h]
  · intro scope fields f; simp [bound]
  · intro extra f
    cases hr : f.required <;> cases hv : accepts f.spec f.value <;> simp [problems, hr, hv]
  · intro scope fields extra values
    simp [submit, List.all_eq_true]
  · intro how extra f; cases how <;> simp [arrange]
  · intro how extra fields scope
    have keep : ∀ f, (arrange (how f) extra f).input = f := by
      intro f
      cases how f <;> rfl
    simp [Function.comp_def, keep]

end Core.FieldDesign
