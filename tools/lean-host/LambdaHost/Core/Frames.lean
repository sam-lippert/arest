import LambdaHost.Core.Serve
import LambdaHost.Core.Layout
import LambdaHost.Core.GridArrangement
import LambdaHost.Core.SurfacePlan
import LambdaHost.Core.FieldDesign

/- The Swing and WPF containers send a path as a list of segments and
draw one listview per pane. Only the resource supplies navigation targets.
The same form serves one pane and a master/detail pair. -/
namespace Core.Serve
namespace Frames

private def text (s : String) : Form := .const (.a s)
private def num (n : Nat) : Form := .const (.n n)
private def empty : Form := .const (.q [])
private def atF (i : Nat) (f : Form) := Form.comp (.sel i) f
private def value (i : Nat) := atF 2 (.sel i)
private def binary (op : String) (a b : Form) := Form.comp (.prim op) (.pair a b)
private def join (sep : String) (xs : Form) := binary "implode" (text sep) xs
private def prop (key : String) (v : Form) := Form.pair (text key) v
private def content (v : Form) := prop "richcontentcell" (listF [prop "Text" v])
private def isEmpty (f : Form) := Form.comp (.prim "null") f
private def parent (path : Form) := Form.comp (.prim "theta:butlast") path

/-- An empty NavigationLink is disabled on both platforms. The one empty
segment sequence is the clickable representation of the root. -/
private def link (path : Form) := Form.cond (isEmpty path) (listF [empty]) path

private def groupRows (title : String) (rows : Form) : Form :=
  .comp (.cond (.prim "null") empty
    (binary "apndl" (prop "sectionheader" (listF [prop "Text" (text title)])) (.prim "id"))) rows

/-- Each fact, in row order, has the primary reading followed by its alternates.
Keep the original predicate and values where there is no spoken reading. -/
private def factRows : Form :=
  let facts := Form.comp (.prim "concat") (.comp (.alpha (.prim "distl")) (value 6))
  let readings := Form.cond (binary "gt" (.prim "length") (num 7)) (value 8) empty
  let raw := content (join "\n" (listF [.sel 1, join " · " (.sel 2)]))
  let words := atF 2 (atF 1 (.sel 2))
  let showFact := Form.cond (isEmpty (.sel 2)) (.comp raw (.sel 1)) (content (join " " words))
  let aligned := binary "eq" (.comp (.prim "length") (.sel 1)) (.comp (.prim "length") (.sel 2))
  .comp (.cond aligned (.comp (.alpha showFact) (.prim "theta:zip")) (.comp (.alpha raw) (.sel 1)))
    (.pair facts readings)

/-- The complete schema remains available through the resource. Keep wide
tables readable by showing a short sample on collections and prefixes. -/
private def columns : Form :=
  let available := binary "member" (value 2) (.const (.q [.a "collection", .a "prefix"]))
  let many := binary "gt" (.comp (.prim "length") (value 5)) (num 6)
  let preview := binary "apndr" (binary "theta:take" (value 5) (num 6)) (text "…")
  .cond available (.cond (isEmpty (value 5)) empty
    (listF [content (join " · " (.cond many preview (value 5)))])) empty

/-- Over ⟨transition, ⟨position, label⟩⟩. SubmitGroup scopes equal
role positions to their own transition in a pane with multiple forms. -/
def fieldBinding : Form :=
  listF [prop "Required" (text "true"), prop "SubmitKey" (atF 1 (.sel 2)), prop "SubmitGroup" (.sel 1)]

/-- The value a field has unless another is given. -/
def fieldValue : Form :=
  .cond (binary "gt" (.comp (.prim "length") (.sel 2)) (num 2)) (listF [prop "Text" (atF 3 (.sel 2))]) empty

def fieldRows (label : Form) : Form :=
  listF [prop "label" (listF [prop "Text" label]),
    prop "textbox" (binary "cat" fieldValue (binary "apndl" (prop "Label" label) fieldBinding))]

def forFields (f : Form) : Form := .comp (eachF f) (.pair (value 1) (value 6))

def submitButton : Form :=
  prop "button" (listF [prop "Title" (value 1), prop "Action" (text "Submit"),
    prop "SubmitGroup" (value 1), prop "NavigationLink" (listF [value 5])])

def offerRows (title label : Form) : Form :=
  let fields := Form.comp (.prim "concat") (forFields (fieldRows label))
  binary "apndl" (content title) (binary "apndr" fields submitButton)

/-- An action without a submit link is a forecast. -/
def actionChoice (forecast offered : Form) : Form :=
  .cond (binary "gt" (.prim "length") (num 5))
    (.cond (isEmpty (value 5)) forecast offered) forecast

def forecastRows (caption : Form) : Form := listF [content caption]

def actionRows : Form :=
  let title := join "" (listF [value 1, text " → ", value 4])
  let forecast := join "" (listF [title, text "\n", value 2, text " · role ", value 3])
  let label := join "" (listF [atF 2 (.sel 2), text " (required)"])
  actionChoice (forecastRows forecast) (offerRows title label)

/-- The group is a UI binding, the complete address is the server's.
The original keys survive even when two displayed labels coincide. -/
def editFieldFor (caption : Form) : Form :=
  let label := atF 2 (.sel 2)
  listF [prop "label" (listF [prop "Text" caption]),
    prop "textbox" (listF [prop "Label" label, prop "Text" (atF 3 (.sel 2)),
      prop "Required" (atF 4 (.sel 2)), prop "SubmitKey" (atF 1 (.sel 2)),
      prop "SubmitGroup" (atF 1 (.sel 1)), prop "Operation" (atF 2 (.sel 1))])]

def editField : Form :=
  let label := atF 2 (.sel 2)
  editFieldFor (.cond (atF 4 (.sel 2)) (join "" (listF [label, text " (required)"])) label)

def editGroup : Form := join "" (listF [text "crud/", value 1])

def editButtonFor (group : Form) : Form :=
  prop "button" (listF [prop "Title" (value 2), prop "Action" (text "Submit"),
    prop "Operation" (value 1), prop "SubmitGroup" group,
    prop "ConfirmationText" (value 5), prop "NavigationLink" (listF [value 3])])

-- Preserve the exact bound key and group, adding the authorized control
-- properties to the portable textbox fallback for older renderers.
def designedField : Form :=
  let props := binary "cat" (atF 2 (atF 2 (.sel 1))) (.sel 2)
  .comp (listF [atF 1 (.sel 1), prop "textbox" props])
    (.pair (.comp editField (.pair (.sel 1) (atF 1 (.sel 2)))) (atF 2 (atF 2 (.sel 2))))

def editRows : Form :=
  let inputs := Form.comp (.prim "concat") (.comp (eachF designedField)
    (.pair (.pair editGroup (value 1)) (binary "theta:zip" (value 4) (value 6))))
  binary "apndr" inputs (editButtonFor editGroup)

private def commandRows : Form :=
  .cond (binary "gt" (.prim "length") (num 9))
    (.cond (binary "eq" (atF 1 (.sel 10)) (text "commands"))
      (groupRows "Changes" (.comp (.prim "concat") (.comp (.alpha editRows) (value 10)))) empty) empty

def readTarget : Form := prop "NavigationLink" (link (.sel 2))

def readButton (title : Form) : Form := prop "button" (listF [prop "Title" title, readTarget])

/-- A parent entry stays selected exactly while its address is current.
The key is the complete segment vector, independent of the caption. -/
def currentButton (title : Form) : Form :=
  let current := binary "eq" (atF 2 (.sel 1)) (.sel 2)
  let marked := prop "button" (listF [prop "Title" title, readTarget, prop "Selected" (text "true")])
  .comp (.cond (.sel 2) (.comp marked (.sel 1)) (.comp (readButton title) (.sel 1)))
    (.pair (.sel 1) current)

def hasState : Form :=
  .cond (binary "gt" (.prim "length") (num 8))
    (.comp (.prim "not") (binary "eq" (value 9) (text ""))) (.const F)

/-- A state alone cannot distinguish finality from a guard or access
decision. Expose only what the current caller can see. -/
def transitionRows (action : Form) : Form :=
  .cond (isEmpty (value 7))
    (.cond hasState (listF [content (text "No transitions available.")]) empty)
    (groupRows "Available transitions" (.comp (.prim "concat") (.comp (.alpha action) (value 7))))

/-- What follows the menu of changes in a resource: its references, its derivation rules and the items of its list. -/
private def after (i : Nat) : Form := Form.cond (binary "gt" (.prim "length") (num 10))
  (.comp (.cond (binary "gt" (.prim "length") (num (i - 1))) (value i) empty) (.comp (.prim "theta:drop") (.pair (.prim "id")
    (.cond (binary "eq" (atF 1 (.sel 10)) (text "commands")) (num 10) (num 9))))) empty

/-- The entries of a list, ⟨name, address⟩, each with what its item shows beside the name, where it shows more. -/
private def entries : Form :=
  let index := Form.comp (.prim "theta:keyed") (.pair (num 1) (.sel 2))
  let found := Form.pair (.sel 1) (binary "theta:at_key" (atF 1 (.sel 1)) (.sel 2))
  let filled := Form.cond (isEmpty (.sel 2)) (.sel 1) (binary "apndr" (.sel 1) (atF 2 (atF 1 (.sel 2))))
  .comp (.cond (isEmpty (.sel 2)) (.sel 1)
    (.comp (.alpha (.comp filled found)) (binary "distr" (.sel 1) index))) (.pair (value 4) (after 3))

/-- The first input is a resource and the second its navigation rows. A list
shows its entries before the lists it is in or is divided into.
Only an explicit Submit button collects input. -/
private def body (action : Form) (current : Bool := true) : Form :=
  let references := groupRows "References" (.comp (.alpha (readButton (.sel 1))) (after 1))
  let explanations := groupRows "Derivation rules" (.comp (.alpha (content (.sel 2))) (after 2))
  let state := Form.cond hasState
    (listF [content (join "  " (listF [text "Current status", value 9]))]) empty
  let listing := binary "eq" (.comp (value 2) (.sel 1)) (text "collection")
  let rows := Form.comp (.prim "concat") (listF [
    .comp state (.sel 1),
    .comp (groupRows "Facts" factRows) (.sel 1),
    .comp explanations (.sel 1), .cond listing empty (.comp references (.sel 1)),
    .comp (transitionRows action) (.sel 1),
    if current then .comp commandRows (.sel 1) else empty,
    .cond (binary "eq" (.comp (value 2) (.sel 1)) (text "item"))
      (groupRows "Related facts" (.sel 2)) (groupRows "Links" (.sel 2)),
    .cond listing (.comp references (.sel 1)) empty,
    .comp (groupRows "Columns" columns) (.sel 1)])
  .comp (.cond (.prim "null") (listF [content (text "No entries")]) (.prim "id")) rows

/-- An entry's Text is its caption, and its name is where it has none. -/
private def titled : Form := .cond (binary "gt" (.prim "length") (num 2))
  (binary "eq" (atF 1 (atF 1 (.sel 3))) (text "Text")) (.const F)

/-- The button of an entry with the rest of what its item shows. -/
private def dressed (button : Form) : Form :=
  let rest := Form.cond titled (.comp (.prim "tl") (.sel 3)) (.sel 3)
  .cond (binary "gt" (.prim "length") (num 2))
    (.pair (atF 1 button) (binary "cat" (atF 2 button) rest)) button

def controlsFor (button action : Form) : Form :=
  let entry := Form.cond (isEmpty (.sel 2)) (content (.sel 1)) (dressed button)
  .comp (body action) (.pair (.prim "id") (.comp (.alpha entry) entries))

-- A disclosure indicator is a platform decoration. Keep the label verbatim.
private def caption := Form.cond titled (atF 2 (atF 1 (.sel 3))) (.sel 1)
def controls : Form := controlsFor (readButton caption) actionRows

private def parentControls : Form :=
  let targets := binary "distr" (.comp entries (.sel 4)) (.comp (value 3) (.sel 1))
  let chosen := Form.comp (.cond (binary "gt" (.comp (.prim "length") (.sel 1)) (num 2))
    (.pair (atF 1 (.sel 2)) (binary "cat" (atF 2 (.sel 2)) (.comp (.cond titled (.comp (.prim "tl") (.sel 3)) (.sel 3)) (.sel 1))))
    (.sel 2)) (.pair (.sel 1) (currentButton caption))
  let entry := Form.cond (isEmpty (atF 2 (.sel 1))) (content (atF 1 (.sel 1))) chosen
  .comp (body actionRows false) (.pair (.sel 4) (.comp (.alpha entry) targets))

/-- The uniform list is one specialization of the shared flow. The
pointer interaction minimum applies when the pane can accommodate it. -/
def listProfile : Layout.Profile := ⟨8, 8, 52, 24⟩

/- A scrolling Flow cell is a single stretch slot. The cell wraps its
content at the available width and can request an unbounded height. Its
Auto track takes the larger of that measurement and the profile minimum.
Each strip is local, so a tall item only shifts the following origins. -/
namespace Strip
open GridArrangement

def cell (key : String) : Child :=
  let slot : Slot := ⟨⟨0,1⟩,0,0,.stretch⟩
  ⟨key,slot,slot,.visible,true⟩

def grid (p : Layout.Profile) (inner start desired : Nat) : Grid :=
  ⟨⟨[inner],p.inset⟩,⟨[p.height desired],p.gap / 2 + start⟩,fun _ => true⟩

def geometry (p : Layout.Profile) (inner start : Nat) (size : Size) : Box :=
  (GridArrangement.place (grid p inner start size.height) (cell "") size).box

/-- Only the horizontal extent is dynamic in the generated minimum frame.
Specialize the other three coordinates before emitting the lambda. -/
def minimum (p : Layout.Profile) := geometry p 0 0 ⟨0,0⟩

def pitch (p : Layout.Profile) := (minimum p).height + p.gap

end Strip

def contentHeight (p : Layout.Profile) : Form :=
  binary "*" (num (Strip.pitch p)) (.prim "length")

/-- After converting the one-based ordinal and removing the margins,
the row input is ⟨inner width, ⟨index, ⟨kind, properties⟩⟩⟩. -/
def placeRow (p : Layout.Profile) : Form :=
  let row := atF 2 (.sel 2)
  let cell := Strip.minimum p
  let top := binary "+" (num cell.y) (binary "*" (num (Strip.pitch p)) (atF 1 (.sel 2)))
  listF [atF 1 row, num cell.x, top, .sel 1, num cell.height, atF 2 row]

def zeroBased : Form :=
  .pair (.sel 1) (.pair (binary "-" (atF 1 (.sel 2)) (num 1)) (atF 2 (.sel 2)))

def placeRows (p : Layout.Profile) : Form :=
  let numbered := binary "theta:zip" (.comp (.prim "theta:iota") (.comp (.prim "length") (.sel 3))) (.sel 3)
  let inner := binary "-" (.sel 1) (num (2 * (Strip.minimum p).x))
  .comp (eachF (.comp (placeRow p) zeroBased)) (.pair inner numbered)

/-- Label the actual parent. A deeper role path includes the collection
and the values fixed by the preceding steps. -/
def parentTitle : Form :=
  .cond (.prim "null") (text "Collections")
    (.cond (isEmpty (.prim "tl")) (.sel 1) (join " / " (.prim "id")))

/-- Place a listview and its controls over ⟨width, path, rows⟩.
The controls occupy the content area below the platform's own chrome. -/
def placeWith (profile : Layout.Profile) : Form :=
  let path := Form.sel 2
  let title := join "  /  " (binary "apndl" (text "AREST") path)
  let back := Form.cond (isEmpty path) empty (link (parent path))
  let backTitle := Form.cond (isEmpty path) (text "") (.comp parentTitle (parent path))
  let height := Form.comp (contentHeight profile) (.sel 3)
  let identity := Form.cond (isEmpty path) (text "root")
    (join "/" (listF [atF 1 path, .comp (.prim "system:numtext") (.comp (.prim "length") path)]))
  let view := listF [text "listview", num 0, num 0, .sel 1, height,
    listF [prop "Title" title, prop "BackLink" back, prop "BackTitle" backTitle,
      prop "Layout" (text "Flow"), prop "Path" path, prop "StackID" identity]]
  binary "apndl" view (placeRows profile)

def place := placeWith listProfile

/-- A pane width is a numeral in Host.core and a number in a native request. -/
private def width (i : Nat) : Form :=
  .comp (.cond (binary "gt" (.prim "id") (num 32)) (.prim "id") (num 32))
    (.comp (.prim "cn:atoi") (.comp (.prim "system:numtext") (atF 2 (atF i (.sel 2)))))

/-- Whether a screen starts with the resource: it is given as its own parent. -/
private def first : Form := binary "eq" (.comp (value 3) (.sel 4)) (.comp (value 3) (.sel 1))

/-- Over ⟨current resource, widths, registered, parent resource⟩. A wide
screen keeps the parent visible. On a single pane BackLink serves that role. -/
private def panes (profile : Layout.Profile) : Form :=
  let place := placeWith profile
  let screen (i : Nat) (resource rows : Form) := Form.comp place
    (listF [width i, .comp (value 3) resource, rows])
  let intro := Form.comp place (listF [width 2, empty,
    listF [content (.cond (isEmpty (.comp (value 3) (.sel 1))) (text "Choose a collection to see its entries.")
      (text "Choose an entry to see what it holds."))]])
  let current := Form.comp controls (.sel 1)
  let master := prop "master" (screen 1 (.sel 1) current)
  .cond (isEmpty (.comp (.prim "tl") (.sel 2))) (listF [master])
    (.cond first (listF [master, prop "detail" intro])
      (listF [prop "master" (screen 1 (.sel 4) parentControls), prop "detail" (screen 2 (.sel 1) current)]))

/-- Return each control kind the platform cannot draw. Include the alert,
which is an unplaced row with the same property representation. -/
private def unpaired : Form :=
  -- Over ⟨panes, registered, alert⟩.
  let rows := Form.comp (.prim "concat") (.comp (.alpha (.sel 2)) (.sel 1))
  let all := binary "cat" rows (.cond (isEmpty (.sel 3)) empty (listF [.sel 3]))
  let kinds := Form.comp (.prim "dedup") (.comp (.alpha (.sel 1)) all)
  let paired := binary "member" (join "" (listF [text "render:", .sel 1])) (.sel 2)
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") paired)) (binary "distr" kinds (.sel 2)))

def notice (outcome title : String) (message : Form) (extra : List Form := []) : Form :=
  prop "alert" (listF ([prop "Title" (text title), prop "Message" message,
    prop "Outcome" (text outcome)] ++ extra))

/-- On ⟨fresh field, old witnesses for its key, fresh designs for its key⟩.
The old value is used only for equality. Missing or ambiguous evidence
cannot supply a caption. Only known non-password controls can display one. -/
def changedField : Form :=
  let single := fun f => binary "eq" (.comp (.prim "length") f) (num 1)
  let prior := atF 2 (atF 1 (.sel 2))
  let design := atF 2 (atF 1 (.sel 3))
  let control := atF 2 (atF 1 design)
  let visible : List FieldDesign.Widget := [.text, .multiline, .date, .time, .choices, .toggle, .slider]
  let known := binary "member" control (.const (.q (visible.map fun w => .a w.name)))
  let current := atF 3 (.sel 1)
  let blank := binary "eq" current (text "")
  let flag := binary "eq" control (text FieldDesign.Widget.toggle.name)
  let display := Form.cond flag (.cond blank (text "off") (text "on"))
    (.cond blank (text "cleared") current)
  let entry := listF [.pair (atF 2 (.sel 1)) display]
  .cond (single (.sel 2)) (.cond (single (.sel 3))
    (.cond (isEmpty design) empty
      (.cond (and2 (binary "eq" (atF 1 (atF 1 design)) (text "Control")) known)
        (.cond (binary "eq" prior current) empty entry) empty)) empty) empty

/-- Each fresh field paired with the two indexes. -/
def fieldEvidence : Form :=
  let lookup := fun n => binary "theta:at_key" (atF 1 (.sel 1)) (atF n (.sel 2))
  listF [.sel 1, lookup 1, lookup 2]

/-- On ⟨old witness, matching update commands⟩. Drive the projection
from the freshly authorized fields in their current display order.
Join both the pre-edit values and current designs by the exact submit key. -/
def changedFields : Form :=
  let update := atF 1 (.sel 2)
  let index := fun rows => binary "theta:keyed" (num 1) rows
  let indexes := Form.pair (index (.sel 1)) (index (.comp (value 6) update))
  let rows := binary "distr" (.comp (value 4) update) indexes
  .cond (binary "eq" (.comp (.prim "length") (.sel 2)) (num 1))
    (.cond (binary "gt" (.comp (.prim "length") update) (num 5))
      (.comp (.prim "concat") (.comp (.alpha (.comp changedField fieldEvidence)) rows)) empty) empty

/-- On ⟨receipt, resource⟩. A legacy receipt, a read-only projection or
an update with no visible change keeps the generic operation name. -/
def editMessage (format : Form) : Form :=
  let op := atF 2 (.sel 1)
  let hasWitness := binary "gt" (.comp (.prim "length") (.sel 1)) (num 4)
  let editing := and2 (binary "eq" (atF 4 (.sel 1)) (text "crud")) (binary "eq" op (text "update"))
  let hasMenu := binary "gt" (.comp (.prim "length") (.sel 2)) (num 9)
  let commands := atF 10 (.sel 2)
  let updates := Form.comp (.filter (binary "eq" (value 1) (text "update"))) (atF 2 commands)
  let changed := Form.comp changedFields (.pair (atF 5 (.sel 1)) updates)
  let message := Form.comp (.cond (isEmpty (.sel 2)) (.sel 1) (.comp format (.sel 2))) (.pair op changed)
  .cond hasWitness (.cond (and2 editing hasMenu)
    (.cond (binary "eq" (atF 1 commands) (text "commands")) message op) op) op

def changeCaption : Form := join " · " (.alpha (join " — " (.prim "id")))

/-- The pair contains the server's receipt and the fresh resource. Only a
commit shows the resulting state. Never infer it from the offered action. -/
def feedbackWith (format : Form) : Form :=
  let refused := Form.cond (isEmpty (.sel 3)) (text "Review the submitted values.")
    (atF 1 (atF 1 (.sel 3)))
  let state := Form.cond (binary "gt" (.prim "length") (num 8)) (value 9) (text "")
  let outcome := atF 1 (.sel 1)
  let committed := fun title message => notice "committed" title message
    [prop "Target" (.comp (value 3) (.sel 2)), prop "State" (.comp state (.sel 2))]
  .cond (isEmpty (.sel 1)) empty <|
  .cond (binary "eq" outcome (text "committed"))
    (.cond (binary "gt" (.comp (.prim "length") (.sel 1)) (num 3))
      (committed "Change saved" (editMessage format))
      (committed "Transition completed" (atF 2 (.sel 1)))) <|
  .cond (binary "eq" outcome (text "refused"))
    (notice "refused" "Submission refused" (.comp refused (.sel 1)))
    (notice "unavailable" "Action unavailable" (text "Review the current choices."))

def feedback := feedbackWith changeCaption

/-- The generated explorer uses a canonical master trail. The identity of
a view is its collection and depth. Replacing the sibling at any depth
also drops deeper views. Never import authorization from a client stack. -/
def trail : Form :=
  let lengths := Form.comp (.prim "theta:iota") (.prim "length")
  let entries := Form.comp (eachF (.prim "theta:take")) (.pair (.prim "id") lengths)
  binary "apndl" empty entries

/-- A pane of tabs over ⟨links, path, width⟩: one projection of what an App starts with. Each tab leads to one of those lists,
and the one whose list or entry is open is selected. Tabs are a view with its items (iFactr's ITabView and ITabItem),
drawn above the other panes by a platform that registers them. -/
def tabs : Form :=
  let open_ := Form.cond (isEmpty (.sel 2)) (.const F) (binary "eq" (atF 1 (atF 2 (.sel 1))) (atF 1 (.sel 2)))
  let item := prop "tabitem" (binary "cat" (listF [prop "Title" (atF 1 (.sel 1)), prop "NavigationLink" (atF 2 (.sel 1))])
    (.cond open_ (listF [prop "Selected" (text "true")]) empty))
  prop "tabs" (binary "apndl" (listF [text "tabview", num 0, num 0, .sel 3, num (Strip.pitch listProfile), empty])
    (.comp (.alpha item) (binary "distr" (.sel 1) (.sel 2))))

def frameWith (plan : SurfacePlan.Plan) : Form :=
  let path := Form.comp (value 3) (.sel 1)
  -- A tab has a stack of its own, which begins at its list and not at the root.
  let stack := fun (p : Form) => Form.cond (.cond (isEmpty p) (.const F)
      (binary "member" (listF [atF 1 p]) (.comp (.alpha (.sel 2)) (.sel 6))))
    (.comp (.prim "tl") (.comp trail p)) (.comp trail p)
  let master := prop "master" (stack path)
  let split := listF [prop "master" (stack (.comp (value 3) (.sel 4))),
    prop "detail" (.cond first empty (listF [path]))]
  let stacks := Form.cond (isEmpty (.comp (.prim "tl") (.sel 2))) (listF [master]) split
  let error := binary "eq" (.comp (value 2) (.sel 1)) (text "error")
  let alert := Form.cond error (prop "alert" (listF [prop "Title" (text "Resource unavailable"),
    prop "Message" (join " " (listF [text "Status", .comp (value 1) (.sel 1)]))]))
    (.comp feedback (.pair (.sel 5) (.sel 1)))
  let shown := Form.cond (isEmpty (.sel 6)) (panes listProfile)
    (binary "apndl" (.comp tabs (listF [.sel 6, path, .cond (isEmpty (.comp (.prim "tl") (.sel 2))) (width 1)
      (binary "+" (width 1) (width 2))])) (panes listProfile))
  .comp (listF [.sel 4, .const plan.style, .sel 1, unpaired, .sel 3])
    (listF [shown, .sel 3, alert, stacks])

def frame := frameWith {}

/-- The App that a screen was opened at, the seventh argument of navigate, or none. -/
def openedAt : Form :=
  .cond (binary "gt" (.comp (.prim "length") (.sel 3)) (num 6)) (.cond (isEmpty (argF 7)) (text "") (argF 7)) (text "")

def resourcesWith (singleOnly : Bool) : Form :=
  let lists := Form.cond (binary "member" (text "render:tabitem") (argF 4))
    (.comp (.prim "app:lists") (listF [dbF, .sel 2, listF [empty, openedAt]])) empty
  -- ⟨the call, those lists⟩: where tabs are drawn, the first of them is open at the start.
  let ofCall := fun (f : Form) => Form.comp f (.sel 1)
  let given := Form.cond (binary "eq" (ofCall (argF 2)) (listF [empty])) empty (ofCall (argF 2))
  let path := Form.cond (isEmpty given) (.cond (isEmpty (.sel 2)) empty (atF 2 (atF 1 (.sel 2)))) given
  let read (p : Form) := Form.comp (.prim "verb:resource") (listF [ofCall dbF, atF 2 (.sel 1), listF [p, ofCall openedAt]])
  let widths := if singleOnly then listF [ofCall (atF 1 (argF 3))] else ofCall (argF 3)
  let single := isEmpty (.comp (.prim "tl") widths)
  let starts := Form.cond (isEmpty path) (.const T) (binary "member" path (.comp (.alpha (.sel 2)) (.sel 2)))
  let above := Form.cond single empty (.cond starts empty (read (parent path)))
  -- Share the root result between the two panes.
  let receipt := Form.cond (binary "gt" (ofCall (.prim "length")) (num 3)) (atF 4 (.sel 1)) empty
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (isEmpty (.sel 4)) (.sel 1) (.sel 4), .sel 5, .sel 6])
    -- Only the host can supply the already authorized post-submit
    -- projection. Client arguments are nested under operand three.
    (.comp (listF [.cond (binary "gt" (ofCall (.prim "length")) (num 4)) (atF 5 (.sel 1)) (read path),
      widths, ofCall (argF 4), above, receipt, .sel 2]) (.pair (.prim "id") lists))

def resources := resourcesWith false

end Frames

/-- navigate [stacks, address, widths, registered, defaults, from, app?]
returns [stacks, style, panes, unpaired, alert] for the addressed resource.
What the App lists is on its root, and is the tabs of a platform that has them, the first of them open at the start.
An internal fourth operand carries a submit outcome, separate from the
client's arguments. The shared renderer pairs the alert with the frame. -/
def navigateF : Form := .comp Frames.frame Frames.resources

def navigateWith (plan : SurfacePlan.Plan) : Form :=
  .comp (Frames.frameWith plan) (Frames.resourcesWith plan.single)

end Core.Serve
