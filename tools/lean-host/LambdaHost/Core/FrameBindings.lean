import LambdaHost.Core.Frames
import LambdaHost.Core.Keyed

/- The bindings between a resource and its interactive controls. Work at the
cut between formatting and binding. The captions can be any text. The proofs
do not need a semantics for the host's string formatting or native drawing. -/
namespace Core.Serve.Frames
namespace Binding

def prop (name : String) (value : Obj) : Obj := .q [.a name, value]

/-- The four members of a forecast, also the prefix of a writable offer. -/
structure Transition where
  name : String
  factType : String
  role : Nat
  destination : String

def Transition.members (t : Transition) : List Obj :=
  [prop "transition" (.a t.name), prop "fact type" (.a t.factType), prop "role" (.n t.role),
   prop "to" (.a t.destination)]

def address (table id tr : String) : Obj := .q [.a "submit", .a table, .a id, .a tr]

def fieldObj (r : String × String) : Obj := .q [.a r.1, .a r.2]

def Transition.offer (t : Transition) (link : Obj) (fields : List (String × String)) : Obj :=
  .q (t.members ++ [prop "submit" link, prop "fields" (.q (fields.map fieldObj))])

def required (tr key : String) : List Obj :=
  [prop "Required" (.a "true"), prop "SubmitKey" (.a key), prop "SubmitGroup" (.a tr)]

def submit (title tr : String) (link : Obj) (more : List Obj) : Obj :=
  .q [.a "button", .q ([prop "Title" (.a title), prop "Action" (.a "Submit"),
    prop "SubmitGroup" (.a tr), prop "NavigationLink" (.q [link])] ++ more)]

def destination (path : List String) : Obj :=
  if path.isEmpty then .q [.q []] else .q (path.map .a)

/-- The path compares as a complete vector. The extra property marks
the selected sibling without changing its navigation address. -/
def navigation (title : String) (path : List String) (selected : Bool) : Obj :=
  let props := [prop "Title" (.a title), prop "NavigationLink" (destination path)]
  .q [.a "button", .q (if selected then props ++ [prop "Selected" (.a "true")] else props)]

def alert (outcome title message : String) (extra : List Obj := []) : Obj :=
  .q [.a "alert",.q ([prop "Title" (.a title), prop "Message" (.a message),
    prop "Outcome" (.a outcome)] ++ extra)]

def offered (key label current : String) : Obj := .q [.a key, .a label, .a current, F]

def control (key widget : String) : Obj :=
  prop key (.q [prop "Control" (.a widget)])

def updateResource (fields designs : List Obj) : Obj :=
  let command := Obj.q [prop "operation" (.a "update"), prop "title" (.a "Save changes"),
    prop "submit" (.q []), prop "fields" (.q fields), prop "confirmation" (.a ""),
    prop "design" (.q designs)]
  .q [prop "status" (.a "200"), prop "kind" (.a "item"), prop "path" (row ["t", "i"]),
    prop "links" (.q []), prop "columns" (.q []), prop "facts" (.q []), prop "actions" (.q []),
    prop "readings" (.q []), prop "state" (.a "s"), prop "commands" (.q [command])]

def updateReceipt (witness : List Obj) : Obj :=
  .q [.a "committed", .a "update", .q [], .a "crud", .q witness]

def saved (message : String) := alert "committed" "Change saved" message
  [prop "Target" (row ["t", "i"]), prop "State" (.a "s")]

def indexedRows (rs : List Obj) : Prop :=
  (∀ r ∈ rs, ∃ k rest, r = .q (k :: rest)) ∧ rs.length < 2 ^ 62

def keysMatch : Prop :=
  ∀ witnesses designs, indexedRows witnesses → indexedRows designs →
    ∃ wi di, keyedP (.q [.n 1, .q witnesses]) = some wi ∧
      keyedP (.q [.n 1, .q designs]) = some di ∧
      ∀ k rest, let field := Obj.q (k :: rest)
                let found := fun rs : List Obj => Obj.q (rs.filter fun r => Obj.beq (Keyed.headO r) k)
                evF fieldEvidence (.q [field, .q [wi, di]]) =
                  some (.q [field, found witnesses, found designs])

/-- The very subforms in controls. Expose the providers of captions without
requiring an implementation of string formatting. -/
def Assembled : Prop :=
  let printed := fun kind text => Form.pair (.const (.a kind)) (listF [.pair (.const (.a "Text")) text])
  ∃ nav title notice label more,
    controls = controlsFor (readButton nav) actionRows ∧
    readButton nav = .pair (.const (.a "button"))
      (listF [.pair (.const (.a "Title")) nav, readTarget]) ∧
    actionRows = actionChoice (forecastRows notice) (offerRows title label more) ∧
    forecastRows notice = listF [printed "richcontentcell" notice] ∧
    offerRows title label more = .comp (.prim "apndr") (.pair
      (.comp (.prim "concat") (forFields (.cond determined (.const (.q [])) (fieldRows label)))) (submitButton title more)) ∧
    fieldRows label = listF [printed "label" label, .pair (.const (.a "textbox"))
      (.comp (.prim "apndl") (.pair (.pair (.const (.a "Label")) label) fieldBinding))]

end Binding

open Binding

/-- The joined evidence depends on the exact key independently of the
order, counts and other keys of the two populations. -/
theorem fieldEvidence_keys : keysMatch := by
  intro ws ds hw hd
  obtain ⟨wi, hwi, w⟩ := Keyed.keyed_find ws hw.1 hw.2
  obtain ⟨di, hdi, d⟩ := Keyed.keyed_find ds hd.1 hd.2
  refine ⟨wi, di, hwi, hdi, ?_⟩
  intro k rest field found
  let input := Obj.q [field, .q [wi, di]]
  let lookup := fun n => Form.comp (.prim "theta:at_key")
    (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel n) (.sel 2)))
  have w' : evF (lookup 1) input = some (found ws) := (w k).1
  have d' : evF (lookup 2) input = some (found ds) := (d k).1
  change evF (listF [.sel 1, lookup 1, lookup 2]) input = _
  rw [evF_listF, List.mapM_cons, List.mapM_cons, List.mapM_cons, w', d']
  rfl

/-- Test the actual selection before the host joins the caption text.
The hidden prior field has no fresh offer. The visible fields, witness
and descriptors have different orders. -/
structure EditFeedback : Prop where
  keys : keysMatch
  legacy : ∀ op details fields designs,
    evF feedback (.q [.q [.a "committed", .a op, details, .a "crud"], updateResource fields designs]) =
      some (saved op)
  hidden : ∀ previous, evF feedback (.q [updateReceipt [Binding.prop "k" (.a previous)],
    updateResource [] []]) = some (saved "update")
  password : ∀ key label previous current,
    evF changedField (.q [offered key label current, .q [Binding.prop key (.a previous)],
      .q [control key "passwordbox"]]) = some (.q [])
  missing : ∀ field designs, evF changedField (.q [field, .q [], .q designs]) = some (.q [])
  ambiguous : ∀ field old x y,
    evF changedField (.q [field, .q [old], .q [x,y]]) = some (.q [])
  duplicate : ∀ field x y designs,
    evF changedField (.q [field, .q [x,y], .q designs]) = some (.q [])
  unchanged : ∀ key label,
    evF changedField (.q [offered key label "same", .q [Binding.prop key (.a "same")],
      .q [control key "textbox"]]) = some (.q [])
  switched : ∀ key label,
    evF changedField (.q [offered key label "T", .q [Binding.prop key (.a "")],
      .q [control key "switch"]]) = some (.q [row [label, "on"]])
  cleared : ∀ key label,
    evF changedField (.q [offered key label "", .q [Binding.prop key (.a "old")],
      .q [control key "textbox"]]) = some (.q [row [label, "cleared"]])
  projected :
    let prior := [Binding.prop "n" (.a "1"), Binding.prop "s" T,
      Binding.prop "p" (.a "old"), Binding.prop "hidden" (.a "private")]
    let fields := [offered "s" "Switch" "", offered "p" "Password" "new", offered "n" "Rank" "2"]
    let designs := [control "p" "passwordbox", control "n" "textbox", control "s" "switch"]
    evF (editMessage (.prim "id")) (.q [updateReceipt prior, updateResource fields designs]) =
      some (.q [row ["Switch", "off"], row ["Rank", "2"]])

theorem editFeedback : EditFeedback where
  keys := fieldEvidence_keys
  legacy := fun _ _ _ _ => rfl
  hidden := fun _ => rfl
  password := fun _ _ _ _ => rfl
  missing := fun _ _ => rfl
  ambiguous := fun _ _ _ _ => rfl
  duplicate := fun _ _ _ _ => rfl
  unchanged := fun _ _ => rfl
  switched := fun _ _ => rfl
  cleared := fun _ _ => rfl
  projected := by with_unfolding_all rfl

/-- A pane binds fields by transition and role in the resource's order.
The read address of the root is ⟨⟨⟩⟩. Even a collection named "submit"
has a read path distinct from a command's tagged address. -/
structure Bindings : Prop where
  assembled : Assembled
  read : ∀ (title label : String) (path : List String),
    let input := Obj.q [.a label, .q (path.map .a)]
    let target := Binding.prop "NavigationLink" (destination path)
    evF readTarget input = some target ∧
    evF (readButton (.const (.a title))) input =
      some (.q [.a "button", .q [Binding.prop "Title" (.a title), target]])
  current : ∀ (title label : String) (path active : List String),
    evF (currentButton (.const (.a title))) (.q [.q [.a label, row path], row active]) =
      some (navigation title path (path == active))
  collections : evF parentTitle (.q []) = some (.a "Collections")
  collection : ∀ t, evF parentTitle (.q [.a t]) = some (.a t)
  refresh : ∀ resource, evF feedback (.q [.q [], resource]) = some (.q [])
  edits : EditFeedback
  committed : ∀ name details path state a b d e f g h,
    let receipt := Obj.q [.a "committed", .a name, details]
    let fields := [a,b,Binding.prop "path" (row path),d,e,f,g,h]
    let banner := fun s => alert "committed" "Transition completed" name
      [Binding.prop "Target" (row path), Binding.prop "State" (.a s)]
    evF feedback (.q [receipt,.q (fields ++ [Binding.prop "state" (.a state)])]) = some (banner state) ∧
    evF feedback (.q [receipt,.q fields]) = some (banner "")
  refused : ∀ name reason fields more resource,
    evF feedback (.q [.q [.a "refused", .a name, .q (.q (.a reason :: fields) :: more)], resource]) =
      some (alert "refused" "Submission refused" reason)
  noReason : ∀ name resource, evF feedback (.q [.q [.a "refused", .a name, .q []], resource]) =
    some (alert "refused" "Submission refused" "Review the submitted values.")
  stale : ∀ name details resource, evF feedback (.q [.q [.a "stale", .a name, details], resource]) =
    some (alert "unavailable" "Action unavailable" "Review the current choices.")
  emptyActions : ∀ action a b c d e f readings state,
    let attrs := [a,b,c,d,e,f, Binding.prop "actions" (.q [])]
    evF (transitionRows action) (.q attrs) = some (.q []) ∧
    evF (transitionRows action) (.q (attrs ++ [readings])) = some (.q []) ∧
    evF (transitionRows action) (.q (attrs ++ [readings, Binding.prop "state" (.a state)])) = some (.q [])
  distinct : ∀ path table id tr, destination path ≠ .q [address table id tr]
  forecast : ∀ (t : Transition) (rs : List (String × String)) (caption : String) (offered : Form),
    let choose := actionChoice (forecastRows (.const (.a caption))) offered
    let out := some (Obj.q [.q [.a "richcontentcell", .q [Binding.prop "Text" (.a caption)]]])
    evF choose (.q t.members) = out ∧ evF choose (t.offer (.q []) rs) = out
  command : ∀ (t : Transition) table id rs fallback offered,
    let link := address table id t.name
    let input := t.offer link rs
    evF (actionChoice fallback offered) input = evF offered input ∧
    ∀ title said more look, evF title input = some (.a said) → evF more input = some (.q look) →
      evF (submitButton title more) input = some (submit said t.name link look)
  value : ∀ tr key label v, evF determined (.q [.a tr, .q [.a key, .a label]]) = some F ∧
    evF determined (.q [.a tr, .q [.a key, .a label, .a v]]) = some T
  fields : ∀ (t : Transition) link rs,
    evF (forFields fieldBinding) (t.offer link rs) =
      some (.q (rs.map fun r => Obj.q (required t.name r.1)))
  identity : ∀ tr key tr' key', required tr key = required tr' key' ↔ tr = tr' ∧ key = key'

theorem bindings : Bindings where
  assembled := ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  read := by
    intro title label path
    cases path <;> exact ⟨rfl, rfl⟩
  current := by
    intro title label path active
    let item := Obj.q [.a label, row path]
    let button := readButton (.const (.a title))
    let marked := Form.pair (.const (.a "button")) (listF [
      .const (Binding.prop "Title" (.a title)), readTarget, .const (Binding.prop "Selected" (.a "true"))])
    let choose := Form.cond (.sel 2) (.comp marked (.sel 1)) (.comp button (.sel 1))
    change evF choose (.q [item, tv (Obj.beq (row path) (row active))]) = _
    rw [beq_rows]
    cases path == active <;> cases path <;> rfl
  collections := rfl
  collection := fun _ => rfl
  refresh := fun _ => rfl
  edits := editFeedback
  committed := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl,rfl⟩
  refused := fun _ _ _ _ _ => rfl
  noReason := fun _ _ => rfl
  stale := fun _ _ _ => rfl
  emptyActions := fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  distinct := by
    intro path table id tr
    cases path <;> simp [destination, address]
  forecast := fun _ _ _ _ => ⟨rfl, rfl⟩
  command := by
    intro t table id rs fallback offered
    refine ⟨rfl, fun title said more look h k => ?_⟩
    let named := fun (key : String) (f : Form) => Form.pair (.const (.a key)) f
    let input := t.offer (address table id t.name) rs
    let props := listF [named "Title" title, named "Action" (.const (.a "Submit")),
      named "SubmitGroup" (.comp (.sel 2) (.sel 1)), named "NavigationLink" (listF [.comp (.sel 2) (.sel 5)])]
    let own := [Binding.prop "Title" (.a said), Binding.prop "Action" (.a "Submit"),
      Binding.prop "SubmitGroup" (.a t.name), Binding.prop "NavigationLink" (.q [address table id t.name])]
    have hp : evF props input = some (.q own) := by
      simp only [props, named, input, evF_pair, evF_listF, List.mapM_cons, List.mapM_nil, h]
      rfl
    have hc : evF (.comp (.prim "concat") (.pair props more)) input = some (.q (own ++ look)) := by
      rw [evF_comp, evF_pair, hp, k]
      exact prim_concat2 _ _
    change evF (.pair (.const (.a "button")) (.comp (.prim "concat") (.pair props more))) input = _
    rw [evF_pair, hc]
    rfl
  value := fun _ _ _ _ => ⟨rfl, rfl⟩
  fields := by
    intro t link rs
    change evF (eachF fieldBinding) (.q [.a t.name, .q (rs.map fieldObj)]) = _
    rw [eachF, evF_comp, evF_prim, prim_distl, Option.bind_some,
      evF_alpha, List.map_map, mapM_map_some _ _ (fun r => Obj.q (required t.name r.1)) rs]
    · rfl
    intro _ _
    rfl
  identity := by
    intro tr key tr' key'
    simp [required, Binding.prop, and_comm]

end Core.Serve.Frames
