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

/-- Rows under a header. A folded group shows its header alone until a person opens it. -/
private def groupRows (title : String) (rows : Form) (folded : Bool := false) : Form :=
  let header := listF (prop "Text" (text title) :: if folded then [prop "Collapsed" (text "true")] else [])
  .comp (.cond (.prim "null") empty (binary "apndl" (prop "sectionheader" header) (.prim "id"))) rows

/-- Rows under a header that they are asked with, folded: what a person opens to say more. -/
private def foldRows (title rows : Form) : Form :=
  let header := prop "sectionheader" (listF [prop "Text" (.sel 1), prop "Collapsed" (text "true")])
  .comp (.cond (isEmpty (.sel 2)) empty (binary "apndl" header (.sel 2))) (.pair title rows)

/-- The value that a list of properties has under a name, or another where it has none. -/
private def got (name : String) (props : Form) (none_ : Form := text "") : Form :=
  .comp (.cond (.prim "null") none_ (atF 2 (.sel 1))) (.comp (.filter (binary "eq" (.sel 1) (text name))) props)

private def both (a b : Form) : Form := .cond a b (.const F)
private def neg (a : Form) : Form := .comp (.prim "not") a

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

def fieldRows (label : Form) : Form :=
  listF [prop "label" (listF [prop "Text" label]),
    prop "textbox" (binary "apndl" (prop "Label" label) fieldBinding)]

/-- Whether the caller determines a field (Commands.actionsFor). A submission without it takes that value, so the page
asks for no such field. -/
def determined : Form := binary "gt" (.comp (.prim "length") (.sel 2)) (num 2)

def forFields (f : Form) : Form := .comp (eachF f) (.pair (value 1) (value 6))

def submitButton (title more : Form) : Form :=
  prop "button" (binary "concat" (listF [prop "Title" title, prop "Action" (text "Submit"),
    prop "SubmitGroup" (value 1), prop "NavigationLink" (listF [value 5])]) more)

def offerRows (title label more : Form) : Form :=
  binary "apndr" (.comp (.prim "concat") (forFields (.cond determined empty (fieldRows label)))) (submitButton title more)

/-- Over ⟨an action, what the page shows of each name⟩: the action, and after what it offers the Text and the Style that the
readings give its Transition, and whether it is folded away (ListItem.labelsSql). A forecast, which offers nothing, stays as it is. -/
private def labeled : Form :=
  let props := Form.comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (binary "theta:at_key" (atF 2 (atF 1 (.sel 1))) (.sel 2))
  .cond (binary "gt" (.comp (.prim "length") (.sel 1)) (num 5)) (binary "cat" (.sel 1) (listF [prop "label" (got "Text" props),
    prop "style" (got "Style" props), prop "folded" (got "Folded" props)])) (.sel 1)

/-- A Transition's name in words: `withdraw-draft` is `Withdraw draft`. -/
private def words : Form :=
  let letters := Form.comp (.alpha (.cond (binary "eq" (.prim "id") (text "-")) (text " ") (.prim "id"))) (.prim "chars")
  let capitals := Form.const (.q ("abcdefghijklmnopqrstuvwxyz".toList.map fun c => .q [.a c.toString, .a c.toUpper.toString]))
  let capital := Form.comp (.cond (isEmpty (.sel 2)) (.sel 1) (atF 2 (atF 1 (atF 1 (.sel 2)))))
    (.pair (.prim "id") (.comp (.filter (binary "eq" (atF 1 (.sel 1)) (.sel 2))) (binary "distr" capitals (.prim "id"))))
  .comp (.cond (.prim "null") (text "") (join "" (binary "apndl" (.comp capital (.sel 1)) (.prim "tl")))) letters

/-- An action without a submit link is a forecast. -/
def actionChoice (forecast offered : Form) : Form :=
  .cond (binary "gt" (.prim "length") (num 5))
    (.cond (isEmpty (value 5)) forecast offered) forecast

def forecastRows (caption : Form) : Form := listF [content caption]

/-- What an action is called: the label the readings give its Transition, or the Transition's own name in words. -/
private def titledAction : Form :=
  let said := Form.cond (binary "gt" (.prim "length") (num 6)) (value 7) (text "")
  .cond (binary "eq" said (text "")) (.comp words (value 1)) said

def actionRows : Form :=
  let forecast := join "" (listF [value 1, text " → ", value 4, text "\n", value 2, text " · role ", value 3])
  let label := join "" (listF [atF 2 (.sel 2), text " (required)"])
  let style := Form.cond (binary "gt" (.prim "length") (num 7)) (value 8) (text "")
  actionChoice (forecastRows forecast) (offerRows titledAction label
    (.cond (binary "eq" style (text "")) empty (listF [prop "Style" style])))

/-- What follows the menu of changes in a resource: its references, its derivation rules and the items of its list. -/
private def after (i : Nat) : Form := Form.cond (binary "gt" (.prim "length") (num 10))
  (.comp (.cond (binary "gt" (.prim "length") (num (i - 1))) (value i) empty) (.comp (.prim "theta:drop") (.pair (.prim "id")
    (.cond (binary "eq" (atF 1 (.sel 10)) (text "commands")) (num 10) (num 9))))) empty

/-- What a page says of itself (ListItem), under no name. -/
private def itself : Form :=
  .comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (.comp (.filter (binary "eq" (.sel 1) (text ""))) (after 3))

/-- The rows of a property that a page shows of itself. -/
private def saidOf (property : String) : Form :=
  .comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (.comp (.filter (binary "eq" (.sel 1) (text property))) itself)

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

def editButtonFor (group : Form) (title : Form := value 2) : Form :=
  prop "button" (listF [prop "Title" title, prop "Action" (text "Submit"),
    prop "Operation" (value 1), prop "SubmitGroup" group,
    prop "ConfirmationText" (value 5), prop "NavigationLink" (listF [value 3])])

-- Preserve the exact bound key and group, adding the authorized control
-- properties to the portable textbox fallback for older renderers.
def designedField : Form :=
  let props := binary "cat" (atF 2 (atF 2 (.sel 1))) (.sel 2)
  .comp (listF [atF 1 (.sel 1), prop "textbox" props])
    (.pair (.comp editField (.pair (.sel 1) (atF 1 (.sel 2)))) (atF 2 (atF 2 (.sel 2))))

/-- Lines of ⟨label, value⟩, and an address where the value leads to a page: as text, and as the rows that a platform may
set apart. -/
private def linesCell (lines : Form) : Form :=
  .comp (.cond (.prim "null") empty (listF [prop "richcontentcell" (listF [
    prop "Text" (join "\n" (.comp (.alpha (join ": " (listF [.sel 1, .sel 2]))) (.prim "id"))), prop "Lines" (.prim "id")])])) lines

/-- Over ⟨command, ⟨what the values of the page's address are called, what is told of them⟩⟩. A new fact's fields that have a
value already, from the page's address or from who asks, are said and not asked for: a submission that leaves a field out
keeps the value it was offered with (Crud.submit). -/
def editRows : Form :=
  let adding := binary "eq" (value 1) (text "create")
  let given := Form.cond adding (.comp (.filter (neg (binary "eq" (.sel 3) (text "")))) (value 4)) empty
  let inputs := Form.comp (.prim "concat") (.comp (eachF designedField)
    (.pair (.pair editGroup (value 1)) (.comp (.cond (.sel 1) (.comp (.filter (binary "eq" (atF 3 (.sel 1)) (text ""))) (.sel 2)) (.sel 2))
      (.pair adding (binary "theta:zip" (value 4) (value 6))))))
  -- Over ⟨field, names⟩, then ⟨the field's value, the names that are its⟩.
  let name := Form.comp (.cond (isEmpty (.sel 2)) (.sel 1) (atF 2 (atF 1 (atF 1 (.sel 2)))))
    (.pair (atF 3 (.sel 1)) (.comp (.filter (binary "eq" (atF 1 (.sel 1)) (.sel 2))) (binary "distr" (.sel 2) (atF 3 (.sel 1)))))
  let lines := linesCell (.comp (.cond (isEmpty (.sel 1)) empty (binary "cat" (.sel 1) (.sel 2)))
    (.pair (.comp (.alpha (.pair (atF 2 (.sel 1)) name)) (binary "distr" (.comp given (.sel 1)) (atF 1 (.sel 2)))) (atF 2 (.sel 2))))
  let title := Form.cond (isEmpty given) (value 2) (text "Save")
  binary "cat" lines (.comp (binary "apndr" inputs (editButtonFor editGroup title)) (.sel 1))

/-- What the caller may enter or change on a page. It folds away beside what the page holds, and stands open where the
page holds nothing else. -/
private def commandRows : Form :=
  let rows := Form.comp (.prim "concat") (.comp (.alpha editRows) (binary "distr" (value 10) (.pair (saidOf "Given") (saidOf "Told"))))
  .cond (binary "gt" (.prim "length") (num 9))
    (.cond (binary "eq" (atF 1 (.sel 10)) (text "commands"))
      (.cond (.cond (binary "eq" (value 2) (text "prefix")) (isEmpty (value 4)) (.const F)) rows (groupRows "Changes" rows true)) empty) empty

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

/-- Over a resource, its actions with what the readings say of them. -/
private def labeledActions : Form :=
  .comp (.alpha labeled) (binary "distr" (value 7) (.comp (.prim "theta:keyed") (.pair (num 1) (after 3))))

/-- Whether an action is the app's own to take, by the readings that label the others. -/
private def away : Form := .cond (binary "gt" (.prim "length") (num 8)) (binary "eq" (value 9) (text "T")) (.const F)

/-- Whether an action asks for something to be filled in. -/
private def asks : Form :=
  .cond (binary "gt" (.prim "length") (num 5)) (neg (isEmpty (.comp (.filter (neg (binary "gt" (.prim "length") (num 2)))) (value 6)))) (.const F)

/-- What the caller may do. The status stands among the fields, and a page with nothing to do says nothing of it. An action
that asks for something stands folded beside the ones that a press takes. -/
def transitionRows (action : Form) : Form :=
  let at_ := fun (pred : Form) => Form.comp (.filter pred) (.prim "id")
  let taken := fun (rows : Form) => groupRows "Actions" (.comp (.prim "concat") (.comp (.alpha action) rows))
  let pressed := at_ (neg asks)
  .cond (isEmpty (value 7)) empty (.comp (.cond (isEmpty pressed) (taken (.prim "id"))
    (binary "cat" (taken pressed) (.comp (.prim "concat") (.comp (.alpha (foldRows titledAction action)) (at_ asks)))))
    (.comp (.filter (neg away)) labeledActions))

/-- The actions that are the app's own to take, folded away. -/
private def appRows (action : Form) : Form :=
  .cond (isEmpty (value 7)) empty (.comp (.prim "concat") (.comp (.alpha action) (.comp (.filter away) labeledActions)))

/-- Whether the caller may enter or change something on a page. -/
private def enters : Form :=
  .cond (binary "gt" (.prim "length") (num 9)) (.cond (binary "eq" (atF 1 (.sel 10)) (text "commands"))
    (neg (isEmpty (value 10))) (.const F)) (.const F)

/-- The entries of a list, ⟨name, address⟩, each with what its item shows beside the name, where it shows more. Those that
do stand first, in the order of the items. An entry of a list of facts leads to the entity that ends its fact, and to
the fact itself for a caller who may change the list, except in place on another page. -/
private def entries (inPlace : Bool := false) : Form :=
  let shown := Form.comp (.filter (neg (binary "eq" (.sel 1) (text "")))) (after 3)
  let index := fun (rows : Form) => Form.comp (.prim "theta:keyed") (.pair (num 1) rows)
  let known := Form.comp (.prim "concat") (.comp (.alpha (.comp (.cond (isEmpty (.sel 2)) empty
      (listF [binary "apndr" (atF 1 (.sel 2)) (atF 2 (.sel 1))])) (.pair (.sel 1) (binary "theta:at_key" (atF 1 (.sel 1)) (.sel 2)))))
    (binary "distr" (.sel 2) (index (.sel 1))))
  let others := Form.comp (.alpha (.sel 1)) (.comp (.filter (isEmpty (binary "theta:at_key" (atF 1 (.sel 1)) (.sel 2))))
    (binary "distr" (.sel 1) (index (.sel 2))))
  let listed := Form.comp (.cond (isEmpty (.sel 2)) (.sel 1) (binary "cat" known others)) (.pair (value 4) shown)
  -- Over ⟨entry, the table that it leads to⟩.
  let led := binary "cat" (listF [atF 1 (.sel 1), listF [.sel 2, atF 1 (.sel 1)]]) (.comp (.prim "tl") (.comp (.prim "tl") (.sel 1)))
  let table := if inPlace then got "Leads" itself else .cond enters (text "") (got "Leads" itself)
  .comp (.cond (binary "eq" (.sel 2) (text "")) (.sel 1) (.comp (.alpha led) (.prim "distr"))) (.pair listed table)

/-- The first input is a resource and the second its navigation rows. A list
shows its entries before the lists it is in or is divided into.
Only an explicit Submit button collects input. -/
private def body (action : Form) (current : Bool := true) : Form :=
  let is := fun (k : String) => binary "eq" (.comp (value 2) (.sel 1)) (text k)
  let references := fun (title : String) (folded : Bool) => groupRows title (.comp (.alpha (readButton (.sel 1))) (after 1)) folded
  let explanations := groupRows "Derivation rules" (.comp (.alpha (content (.sel 2))) (after 2)) true
  let state := Form.cond hasState
    (listF [content (join "  " (listF [text "Current status", value 9]))]) empty
  let rows := Form.comp (.prim "concat") (listF [
    .comp state (.sel 1),
    .comp (groupRows "Facts" factRows) (.sel 1),
    .comp (transitionRows action) (.sel 1),
    .cond (is "item") (groupRows "Related facts" (.sel 2)) (.sel 2),
    if current then .comp commandRows (.sel 1) else empty,
    .cond (is "fact") (.comp (references "About" false) (.sel 1)) (.comp (references "Related lists" true) (.sel 1)),
    .comp explanations (.sel 1),
    .comp (groupRows "Columns" columns true) (.sel 1)])
  .comp (.cond (.prim "null") (listF [content (text "No entries")]) (.prim "id")) rows

/-- An entry's Text is its caption, and its name is where it has none. -/
private def titled : Form := .cond (binary "gt" (.prim "length") (num 2))
  (binary "eq" (atF 1 (atF 1 (.sel 3))) (text "Text")) (.const F)

/-- The button of an entry with the rest of what its item shows. -/
private def dressed (button : Form) : Form :=
  let rest := Form.comp (.alpha (.cond (binary "eq" (.sel 1) (text "Status")) (.pair (text "DateText") (.sel 2)) (.prim "id")))
    (.cond titled (.comp (.prim "tl") (.sel 3)) (.sel 3))
  .cond (binary "gt" (.prim "length") (num 2))
    (.pair (atF 1 button) (binary "cat" (atF 2 button) rest)) button

def controlsFor (button action : Form) : Form :=
  let entry := Form.cond (isEmpty (.sel 2)) (content (.sel 1)) (dressed button)
  .comp (body action) (.pair (.prim "id") (.comp (.alpha entry) (entries)))

-- A disclosure indicator is a platform decoration. Keep the label verbatim.
private def caption := Form.cond titled (atF 2 (atF 1 (.sel 3))) (.sel 1)
def controls : Form := controlsFor (readButton caption) actionRows

/-! ### An entity's page

What an entity's page says stands in the order in which a person asks for it: what the entity is, its fields and its
text; what the caller may do with it; and each list of its facts in place, under the reading that says them. What is
empty, and what only says that something holds, folds away. The page reads each of its lists as the caller who follows
its link does (Commands.resource), so a list shows what the caller may see there. -/

/-- The most entries of a list that stand in place, where none has a date. A longer list is a link away. -/
def few : Nat := 8

/-- Over a resource, the fields its facts say: ⟨label, value, the noun of the value, what the value is called⟩ of each fact of
two roles, the value beside the entity's own name. A fact that fills the page's own text, date or names is not said twice, and what goes by the
entity's own name says nothing beside it. -/
private def factFields : Form :=
  let index := Form.comp (.prim "theta:keyed") (.pair (num 1) (after 3))
  -- Over ⟨⟨fact type, rows⟩, ⟨index, the entity, what the page shows of it⟩⟩.
  let row := atF 1 (atF 2 (.sel 1))
  let props := Form.comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (binary "theta:at_key" (atF 1 (.sel 1)) (atF 1 (.sel 2)))
  let other := Form.cond (binary "eq" (.comp (.sel 1) row) (atF 2 (.sel 2))) (.comp (.sel 2) row) (.comp (.sel 1) row)
  let line := listF [listF [.cond (binary "eq" (got "Text" props) (text "")) (atF 1 (.sel 1)) (got "Text" props), other, got "Noun" props, got "Called" props]]
  let told := both (binary "eq" (.comp (.prim "length") row) (num 2)) (neg (binary "eq" other (atF 2 (.sel 2))))
  let field := Form.cond told (.cond (binary "eq" (got "Fills" props) (text "")) line
    (.cond (binary "member" other (.comp (.alpha (.sel 2)) (atF 3 (.sel 2)))) empty line)) empty
  .comp (.prim "concat") (.comp (.alpha field) (binary "distr" (value 6) (listF [index, .comp (.sel 2) (value 3), itself])))

/-- Over a resource, what its facts of one role say of the entity: `is accepted`. -/
private def flags : Form :=
  let index := Form.comp (.prim "theta:keyed") (.pair (num 1) (after 3))
  let props := Form.comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (binary "theta:at_key" (atF 1 (.sel 1)) (.sel 2))
  .comp (.alpha (.cond (binary "eq" (got "Text" props) (text "")) (atF 1 (.sel 1)) (got "Text" props)))
    (.comp (.filter (binary "eq" (.comp (.prim "length") (atF 1 (atF 2 (.sel 1)))) (num 1))) (binary "distr" (value 6) index))

/-- Over a resource, what it is called: an entity by its type and its own text, or by its type and its name, and a list by
what it is a list of. -/
def titleOf : Form :=
  let named := join "  /  " (binary "apndl" (text "AREST") (value 3))
  let type := got "Type" itself
  let own := got "Text" itself
  .cond (isEmpty (value 3)) (text "AREST") (.cond (binary "eq" type (text "")) named
    (.cond (binary "eq" (value 2) (text "item"))
      (join " " (.cond (binary "eq" own (text "")) (listF [type, .comp (.sel 2) (value 3)]) (listF [type, text "·", own]))) type))

/-- Over fields ⟨label, value, noun, called⟩, each noun's value once: two facts may say the same of the entity. -/
private def once : Form :=
  let named := neg (binary "eq" (atF 3 (.sel 1)) (text ""))
  let same := Form.comp (.filter (binary "eq" (.comp (.prim "tl") (.sel 1)) (.comp (.prim "tl") (.sel 2)))) (binary "distr" (.sel 2) (.sel 1))
  .comp (.alpha (.sel 1)) (.comp (.filter (.cond named (binary "eq" (.sel 1) (atF 1 (atF 1 same))) (.const T)))
    (binary "distr" (.prim "id") (.prim "id")))

/-- Over ⟨fields ⟨label, value, noun, called⟩ …, the references ⟨label, address⟩ …⟩, the lines ⟨label, value⟩ of the fields,
and the address of the entity that a value names where a reference leads to it. An entity is said by what it is called, and one
that is called something in one field is not named by its identifier in another. The only field of a noun is called by it. -/
private def fieldLines : Form :=
  let field := Form.sel 1
  let alike := Form.comp (.filter (binary "eq" (atF 3 (.sel 1)) (.sel 2))) (binary "distr" (atF 1 (.sel 2)) (atF 3 field))
  let only := both (neg (binary "eq" (atF 3 field) (text ""))) (binary "eq" (.comp (.prim "length") alike) (num 1))
  let refs := Form.comp (.alpha (atF 2 (.sel 1))) (.comp (.filter (.cond (binary "eq" (.comp (.prim "length") (atF 2 (.sel 1))) (num 2))
      (binary "eq" (atF 2 (atF 2 (.sel 1))) (.sel 2)) (.const F)))
    (binary "distr" (atF 2 (.sel 2)) (atF 2 field)))
  let squeezed := join "" (.comp (.filter (neg (binary "eq" (.prim "id") (text " ")))) (.comp (.prim "chars") (atF 3 field)))
  let exact := Form.comp (.filter (binary "eq" (atF 1 (.sel 1)) (.sel 2))) (binary "distr" refs squeezed)
  let address := Form.comp (.cond (isEmpty (.sel 1)) (.cond (binary "eq" (.comp (.prim "length") (.sel 2)) (num 1)) (.sel 2) empty)
    (listF [atF 1 (atF 1 (.sel 1))])) (.pair exact refs)
  let bare := binary "eq" (atF 4 field) (text "")
  let shown := Form.cond bare (atF 2 field) (atF 4 field)
  let called := Form.comp (.filter (both (binary "eq" (atF 2 (.sel 1)) (atF 2 (.sel 2))) (neg (binary "eq" (atF 4 (.sel 1)) (text "")))))
    (binary "distr" (atF 1 (.sel 2)) field)
  let twice := Form.cond bare (.cond (isEmpty address) (.const F) (neg (isEmpty called))) (.const F)
  .comp (.alpha (binary "cat" (.pair (.cond only (atF 3 field) (atF 1 field)) shown) address))
    (.comp (.filter (neg twice)) (binary "distr" (.sel 1) (.prim "id")))

/-- The forms among the lists ⟨entry, list⟩ of an entity, ⟨the page, the values its fields have already, the roles that
are left⟩: where the caller may say a new fact about the entity. -/
private def forms : Form :=
  let list := Form.sel 2
  let fields := atF 2 (atF 4 (atF 1 (.comp (value 10) list)))
  let given := Form.comp (.alpha (.sel 3)) (.comp (.filter (neg (binary "eq" (.sel 3) (text "")))) fields)
  let adds := Form.cond (.comp enters list) (binary "eq" (atF 2 (atF 1 (atF 1 (.comp (value 10) list)))) (text "create")) (.const F)
  .comp (.alpha (.comp (listF [.sel 1, .sel 2, binary "theta:drop" (.sel 3) (.comp (.prim "length") (.sel 2))])
    (listF [atF 1 (.comp (value 3) list), given, .comp (value 5) list]))) (.comp (.filter adds) (.prim "id"))

/-- Over ⟨list, forms⟩: the entries of the list. A list of facts of three roles or more says of each entry something about
the entity and it. Where the caller may say the same of the two themself, in a fact whose roles left to fill are the ones
the list still has, an entry leads to the form for it, and else to its own page: a reply is held by a rule for a reason,
and a person judges it to keep the rule for a reason. -/
private def answered : Form :=
  let left := binary "theta:drop" (.comp (value 5) (.sel 1)) (.comp (.prim "length") (.comp (.prim "tl") (.comp (value 3) (.sel 1))))
  let fit := Form.comp (.alpha (.sel 1)) (.comp (.filter (binary "eq" (atF 3 (.sel 1)) (.sel 2))) (binary "distr" (.sel 2) left))
  let wide := both (binary "gt" (.comp (.prim "length") left) (num 1)) (neg (.comp enters (.sel 1)))
  -- Over ⟨entry, the form⟩.
  let led := binary "cat" (listF [atF 1 (.sel 1), binary "apndr" (binary "apndl" (atF 1 (.sel 2)) (atF 2 (.sel 2))) (atF 1 (.sel 1))])
    (.comp (.prim "tl") (.comp (.prim "tl") (.sel 1)))
  .comp (.cond (isEmpty (.sel 2)) (.sel 1) (.comp (.alpha led) (binary "distr" (.sel 1) (atF 1 (.sel 2)))))
    (.pair (.comp (entries true) (.sel 1)) (.cond wide fit empty))

/-- Over ⟨an entry of a list, ⟨name, what it is called⟩ …⟩: the entry, called by that where no text of its own names it. So a
request that is its own message goes by one name in its fields and in its thread. -/
private def named_ : Form :=
  let found := Form.comp (.filter (binary "eq" (atF 1 (.sel 1)) (.sel 2))) (binary "distr" (.sel 2) (atF 1 (.sel 1)))
  .cond (.comp titled (.sel 1)) (.sel 1) (.cond (isEmpty found) (.sel 1)
    (listF [atF 1 (.sel 1), atF 2 (.sel 1), binary "apndl" (.pair (text "Text") (atF 2 (atF 1 (atF 1 found))))
      (.comp (.cond (binary "gt" (.prim "length") (num 2)) (.sel 3) empty) (.sel 1))]))

/-- Over ⟨resource, ⟨entry, the list it leads to⟩ …⟩: the rows of an entity's page. -/
def entityRows (action : Form) : Form :=
  let page := fun (f : Form) => Form.comp f (.sel 1)
  let given := fun (label : String) (name : String) =>
    Form.comp (.cond (binary "eq" (.prim "id") (text "")) empty (listF [listF [text label, .prim "id", text label, text ""]])) (page (got name itself))
  -- Over ⟨entry, list⟩. A page of the same entity, as another of its types, is no list.
  let list := neg (binary "eq" (.comp (value 2) (.sel 2)) (text "item"))
  let same := Form.comp (.filter (neg list)) (.sel 2)
  let status := page (.cond hasState (listF [listF [text "Status", value 9, text "Status", text ""]]) empty)
  let beside := Form.comp (.prim "concat") (.comp (.alpha (.comp factFields (.sel 2))) same)
  -- The page's date is said as that, and not again by the fact that gives it to another of the entity's types.
  let again := both (neg (binary "eq" (atF 3 (.sel 1)) (text "Date"))) (binary "eq" (atF 2 (.sel 1)) (.sel 2))
  let fields := Form.comp (.alpha (.sel 1)) (.comp (.filter (neg again)) (binary "distr" (.comp once (.comp (.prim "dedup")
    (.comp (.prim "concat") (listF [status, given "From" "From", given "To" "To", given "Date" "DateText", page factFields, beside]))))
    (page (got "DateText" itself))))
  let own_ := page (got "MessageText" itself)
  let held := neg (isEmpty (.comp (value 4) (.sel 2)))
  let enters := Form.comp enters (.sel 2)
  -- From here on some rows are over ⟨⟨entry, list⟩, ⟨the forms, the entity's name, its date, its text, the texts that the
  -- lists in the order of time say, what the entity and those its fields name are called⟩⟩.
  let shown := Form.comp (.alpha (.comp (dressed (readButton caption)) named_))
    (binary "distr" (.comp answered (.pair (atF 2 (.sel 1)) (atF 1 (.sel 2)))) (atF 6 (.sel 2)))
  let names := Form.comp (.filter (neg (binary "eq" (.sel 2) (text ""))))
    (binary "apndl" (page (.pair (.cond (isEmpty (value 3)) (text "") (atF 2 (value 3))) (got "Text" itself)))
      (.comp (.alpha (.pair (.sel 2) (.sel 4))) fields))
  -- A list whose one entry goes by the entity's own name is of the entity itself, as another of its types.
  let itself_ := Form.comp (.cond (binary "eq" (.comp (.prim "length") (.sel 1)) (num 1)) (binary "eq" (atF 1 (atF 1 (.sel 1))) (.sel 2)) (.const F))
    (.pair (.comp (value 4) (atF 2 (.sel 1))) (atF 2 (.sel 2)))
  let says := Form.comp (.filter (neg (binary "eq" (.prim "id") (text "")))) (.comp (.alpha (got "MessageText" (.sel 2)))
    (.comp (.filter (neg (binary "eq" (.sel 1) (text "")))) (.comp (after 3) (.sel 2))))
  -- What happened at a time is read in its order, so its list stands whole and before the others.
  let dated := neg (isEmpty (.comp (.filter (binary "member" (text "DateText") (.comp (.alpha (.sel 1)) (.sel 2)))) (.comp (after 3) (.sel 2))))
  let chat := Form.comp (.prim "concat") (.comp (.alpha says) (.comp (.filter (both list dated)) (.sel 2)))
  let lists := binary "distr" (.sel 2) (listF [.comp forms (.sel 2), atF 2 (page (value 3)), page (got "DateText" itself), own_, chat, names])
  let ctx := fun (i : Nat) => atF i (.sel 2)
  -- The text of an entity comes after what was said before it: what a reply answers is read first. A text that an entry
  -- of a list says already is not said again, and neither is a list whose every entry is.
  let whole := Form.comp (.cond (.cond (binary "eq" (.sel 1) (text "")) (.const T) (binary "member" (.sel 1) (.sel 2))) empty
    (listF [content (.sel 1)])) (.pair own_ chat)
  let first := Form.comp (.cond (.prim "null") (text "") (got "DateText" (atF 2 (.sel 1))))
    (.comp (.filter (neg (binary "eq" (.sel 1) (text "")))) (.comp (after 3) (atF 2 (.sel 1))))
  let earlier := Form.cond (binary "eq" (ctx 4) (text "")) (.const F)
    (.cond (binary "eq" (ctx 3) (text "")) (.const T) (binary "gt" (ctx 3) first))
  let again_ := Form.comp (.cond (isEmpty (.sel 1)) (.const F) (.cond (binary "eq" (.comp (.prim "length") (.sel 1)) (.sel 3))
      (isEmpty (.comp (.filter (neg (binary "member" (.sel 1) (.sel 2)))) (binary "distr" (.sel 1) (.sel 2)))) (.const F)))
    (listF [.comp says (.sel 1), ctx 5, .comp (.prim "length") (.comp (value 4) (atF 2 (.sel 1)))])
  let count := Form.comp (.prim "length") (.comp (value 4) (.sel 2))
  let long := both (neg dated) (binary "gt" count (num few))
  let header := prop "sectionheader" (listF [prop "Text" (.comp caption (.sel 1))])
  let section_ := binary "apndl" (.comp header (.sel 1)) shown
  let counted := prop "button" (listF [prop "Title" (join " · " (listF [.comp caption (.sel 1), .comp (.prim "system:numtext") count])),
    prop "NavigationLink" (atF 2 (.sel 1))])
  let longer := Form.comp (.alpha counted) (.comp (.filter (both list long)) (.sel 2))
  let sections := fun (pred : Form) => Form.comp (.prim "concat") (.comp (.alpha section_)
    (.comp (.filter (both (both (.comp (both list held) (.sel 1)) pred) (neg itself_))) lists))
  let link_ := Form.comp (readButton caption) (.sel 1)
  let links := fun (pred : Form) => Form.comp (.alpha link_) (.comp (.filter (both list pred)) (.sel 2))
  let lone := Form.comp (.alpha (.comp link_ (.sel 1))) (.comp (.filter (both (.comp (both list held) (.sel 1)) itself_)) lists)
  -- A reference that a field leads to already is not said again, and one that goes by the entity's own name is folded away.
  let linked := Form.comp fieldLines (.pair fields (page (after 1)))
  let entity := binary "eq" (.comp (.prim "length") (atF 2 (.sel 1))) (num 2)
  let own := Form.cond entity (binary "eq" (atF 2 (atF 2 (.sel 1))) (atF 2 (.sel 2))) (.const F)
  let shownTo := binary "member" (atF 2 (.sel 1)) (atF 1 (.sel 2))
  let refs := fun (pred : Form) => Form.comp (.alpha (readButton (.sel 1))) (.comp (.alpha (.sel 1)) (.comp (.filter pred)
    (binary "distr" (page (after 1)) (.pair (.comp (.alpha (.sel 3)) (.comp (.filter (binary "gt" (.prim "length") (num 2))) linked))
      (atF 2 (page (value 3)))))))
  let said := Form.comp (.cond (.prim "null") empty (listF [content (join ", " (.prim "id"))])) (.comp (.prim "dedup")
    (binary "cat" (page flags) (.comp (.prim "concat") (.comp (.alpha (.comp flags (.sel 2))) same))))
  let at_ := fun (pred : Form) => Form.comp pred (.sel 1)
  let repeated := Form.comp (.alpha (.comp counted (.sel 1))) (.comp (.filter (both (at_ (both (both list held) (neg dated))) again_)) lists)
  .comp (.prim "concat") (listF [
    linesCell linked, refs (both entity (both (neg own) (neg shownTo))), sections (both (at_ dated) earlier), whole,
    sections (both (at_ dated) (neg earlier)), sections (both (at_ (both (neg dated) (neg long))) (neg again_)),
    page (transitionRows action), groupRows "Add" (links enters) true, page commandRows,
    groupRows "More" (.comp (.prim "concat") (listF [said, longer, repeated, lone, links (both (neg held) (neg enters)),
      refs (.cond entity own (.const T)), page (appRows action)])) true,
    page (groupRows "Derivation rules" (.comp (.alpha (content (.sel 2))) (after 2)) true)])

/-- The rows of the diagram: each rank under its header, and under the name of each of its types the functions that lead
from it to others. A type with a list of its own is a link to it. -/
def rankRows : Form :=
  let header := prop "sectionheader" (listF [prop "Text" (join " " (listF [text "Rank", .sel 1]))])
  -- over ⟨rank, ⟨⟨rank, name, functions⟩, the links keyed⟩⟩
  let fact := fun (k : Nat) => atF k (atF 1 (.sel 2))
  let list := binary "theta:at_key" (fact 2) (atF 2 (.sel 2))
  let said := Form.cond (isEmpty (fact 3)) empty (listF [listF [text "Subtext", join " · " (fact 3)]])
  let type := Form.cond (isEmpty list) (prop "label" (listF [prop "Text" (fact 2)]))
    (.comp (dressed (readButton (.sel 1))) (listF [fact 2, atF 2 (.comp (.sel 1) list), said]))
  let rank := binary "apndl" header (.comp (.alpha type)
    (.comp (.filter (binary "eq" (.sel 1) (atF 1 (atF 1 (.sel 2))))) (.prim "distl")))
  .comp (.prim "concat") (.comp (.alpha rank) (binary "distr" (.comp (.prim "dedup") (.comp (.alpha (.sel 1)) (value 6)))
    (binary "distr" (value 6) (binary "theta:keyed" (num 1) (value 4)))))

/-- Over ⟨resource, ⟨entry, the list it leads to⟩ …⟩: the rows of any page. -/
def pageRows : Form :=
  let is := fun (k : String) => binary "eq" (.comp (value 2) (.sel 1)) (text k)
  .cond (is "item") (entityRows actionRows) (.comp (.cond (binary "eq" (value 2) (text "diagram")) rankRows controls) (.sel 1))

private def parentControls : Form :=
  let targets := binary "distr" (.comp (entries) (.sel 4)) (.comp (value 3) (.sel 1))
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

/-- Place a listview and its controls over ⟨width, path, rows, title, the pages before it, what the last of them is called⟩.
The controls occupy the content area below the platform's own chrome. -/
def placeWith (profile : Layout.Profile) : Form :=
  let path := Form.sel 2
  let before := Form.comp (.cond (isEmpty (.prim "id")) (listF [empty, text ""])
    (.comp (listF [link (.prim "id"), parentTitle]) (.prim "theta:last"))) (.sel 5)
  let height := Form.comp (contentHeight profile) (.sel 3)
  let identity := Form.cond (isEmpty path) (text "root")
    (join "/" (listF [atF 1 path, .comp (.prim "system:numtext") (.comp (.prim "length") path)]))
  let view := listF [text "listview", num 0, num 0, .sel 1, height,
    listF [prop "Title" (.sel 4), prop "BackLink" (atF 1 before),
      prop "BackTitle" (.cond (binary "eq" (.sel 6) (text "")) (atF 2 before) (.sel 6)),
      prop "Layout" (text "Flow"), prop "Path" path, prop "StackID" identity]]
  binary "apndl" view (placeRows profile)

def place := placeWith listProfile

/-- A pane width is a numeral in Host.core and a number in a native request. -/
private def width (i : Nat) : Form :=
  .comp (.cond (binary "gt" (.prim "id") (num 32)) (.prim "id") (num 32))
    (.comp (.prim "cn:atoi") (.comp (.prim "system:numtext") (atF 2 (atF i (.sel 2)))))

/-- Whether a screen starts with the resource: it is given as its own parent. -/
private def first : Form := binary "eq" (.comp (value 3) (.sel 4)) (.comp (value 3) (.sel 1))

/-- Over ⟨the pages before one, what the values of its address are called⟩: what the last of them is called, where it is the
page of an entity that the address names. -/
private def calledBefore : Form :=
  let key := Form.comp (.cond (.prim "null") (text "") (.comp (.cond (binary "eq" (.prim "length") (num 2)) (.sel 2) (text ""))
    (.prim "theta:last"))) (.sel 1)
  .comp (.cond (.prim "null") (text "") (atF 2 (atF 1 (.sel 1))))
    (.comp (.filter (binary "eq" (atF 1 (.sel 1)) (.sel 2))) (binary "distr" (.sel 2) key))

/-- Over ⟨current resource, widths, registered, parent resource, receipt, the App's lists, the lists of an entity, the
stacks⟩. A wide screen keeps the list that the page was opened from visible. On a single pane BackLink serves that role. -/
private def panes (profile : Layout.Profile) : Form :=
  let place := placeWith profile
  let before (i : Nat) := Form.comp (.cond (.prim "null") empty (.prim "theta:butlast")) (atF i (.sel 8))
  let screen (i : Nat) (resource rows before : Form) := Form.comp place
    (listF [width i, .comp (value 3) resource, rows, .comp titleOf resource, before,
      .comp calledBefore (.pair before (.comp (saidOf "Given") resource))])
  -- What stands on the right before an entry is opened belongs to the same page, so reading it anew stays there.
  let intro := Form.comp place (listF [width 2, .comp (value 3) (.sel 1),
    listF [content (.cond (isEmpty (.comp (value 3) (.sel 1))) (text "Choose a collection to see its entries.")
      (text "Choose an entry to see what it holds."))], text "", empty, text ""])
  let current := Form.comp pageRows (.pair (.sel 1) (.sel 7))
  let master := prop "master" (screen 1 (.sel 1) current (before 1))
  .cond (isEmpty (.comp (.prim "tl") (.sel 2))) (listF [master])
    (.cond first (listF [master, prop "detail" intro])
      (listF [prop "master" (screen 1 (.sel 4) parentControls (before 1)), prop "detail" (screen 2 (.sel 1) current (before 2))]))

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
and the one where the way to the open page began is selected. Tabs are a view with its items (iFactr's ITabView and ITabItem),
drawn above the other panes by a platform that registers them. -/
def tabs : Form :=
  let open_ := Form.cond (isEmpty (.sel 2)) (.const F) (binary "eq" (atF 1 (atF 2 (.sel 1))) (atF 1 (.sel 2)))
  let item := prop "tabitem" (binary "cat" (listF [prop "Title" (atF 1 (.sel 1)), prop "NavigationLink" (atF 2 (.sel 1))])
    (.cond open_ (listF [prop "Selected" (text "true")]) empty))
  prop "tabs" (binary "apndl" (listF [text "tabview", num 0, num 0, .sel 3, num (Strip.pitch listProfile), empty])
    (.comp (.alpha item) (binary "distr" (.sel 1) (.sel 2))))

def frameWith (plan : SurfacePlan.Plan) : Form :=
  let path := Form.comp (value 3) (.sel 1)
  let stacks := Form.cond (isEmpty (.comp (.prim "tl") (.sel 2))) (listF [prop "master" (atF 1 (.sel 8))])
    (listF [prop "master" (atF 1 (.sel 8)), prop "detail" (atF 2 (.sel 8))])
  let error := binary "eq" (.comp (value 2) (.sel 1)) (text "error")
  let alert := Form.cond error (prop "alert" (listF [prop "Title" (text "Resource unavailable"),
    prop "Message" (join " " (listF [text "Status", .comp (value 1) (.sel 1)]))]))
    (.comp feedback (.pair (.sel 5) (.sel 1)))
  let shown := Form.cond (isEmpty (.sel 6)) (panes listProfile)
    (binary "apndl" (.comp tabs (listF [.sel 6, .cond (isEmpty (atF 1 (.sel 8))) path (atF 1 (atF 1 (.sel 8))), .cond (isEmpty (.comp (.prim "tl") (.sel 2))) (width 1)
      (binary "+" (width 1) (width 2))])) (panes listProfile))
  .comp (listF [.sel 4, .const plan.style, .sel 1, unpaired, .sel 3])
    (listF [shown, .sel 3, alert, stacks])

def frame := frameWith {}

/-- The App that a screen was opened at, the seventh argument of navigate, or none. -/
def openedAt : Form :=
  .cond (binary "gt" (.comp (.prim "length") (.sel 3)) (num 6)) (.cond (isEmpty (argF 7)) (text "") (argF 7)) (text "")

/-- Over ⟨a stack of addresses, an address⟩: the stack with that address on top. An address that is on it already is
returned to, as in PaneProgram, and what stood above it is gone. -/
def pushed : Form :=
  let depths := Form.comp (.prim "theta:iota") (.comp (.prim "length") (.sel 1))
  let parts := Form.comp (eachF (.prim "theta:take")) (.pair (.sel 1) depths)
  let back := Form.comp (.filter (binary "eq" (.comp (.prim "theta:last") (.sel 1)) (.sel 2))) (binary "distr" parts (.sel 2))
  .cond (binary "member" (.sel 2) (.sel 1)) (atF 1 (.comp (.sel 1) back)) (binary "apndr" (.sel 1) (.sel 2))

/-- The resources of a screen. The page that an address was opened from stays beside it: the list on the left, and a list
that was open on the right moves to the left when one of its entries is opened. A client's stacks only say where the
person came from. Each page is read anew, as far as the caller may see it. -/
def resourcesWith (singleOnly : Bool) : Form :=
  let lists := Form.cond (binary "member" (text "render:tabitem") (argF 4))
    (.comp (.prim "app:lists") (listF [dbF, .sel 2, listF [empty, openedAt]])) empty
  -- ⟨the call, those lists⟩: where tabs are drawn, the first of them is open at the start.
  let ofCall := fun (f : Form) => Form.comp f (.sel 1)
  let given := Form.cond (binary "eq" (ofCall (argF 2)) (listF [empty])) empty (ofCall (argF 2))
  let path := Form.cond (isEmpty given) (.cond (isEmpty (.sel 2)) empty (atF 2 (atF 1 (.sel 2)))) given
  let read (p : Form) := Form.comp (.prim "verb:resource") (listF [ofCall dbF, atF 2 (.sel 1), listF [p, ofCall openedAt]])
  let widths := if singleOnly then listF [ofCall (atF 1 (argF 3))] else ofCall (argF 3)
  -- ⟨the pane that the address was opened from, the stack of the left pane, the stack of the right one⟩, or nothing.
  let stack := fun (pane : String) => Form.comp (.cond (.prim "null") empty (atF 2 (.sel 1)))
    (.comp (.filter (binary "eq" (.sel 1) (text pane))) (argF 1))
  let came := ofCall (.cond (binary "gt" (.comp (.prim "length") (.sel 3)) (num 5)) (.cond (isEmpty (argF 6)) empty
    (.comp (.cond (isEmpty (.sel 2)) empty (.prim "id")) (listF [argF 6, stack "master", stack "detail"]))) empty)
  -- From here over ⟨the call, those lists, the address, the widths, where the person came from⟩.
  let p := Form.sel 3
  let single := isEmpty (.comp (.prim "tl") (.sel 4))
  let starts := Form.cond (isEmpty p) (.const T) (binary "member" p (.comp (.alpha (.sel 2)) (.sel 2)))
  let last := fun (i : Nat) => Form.comp (.prim "theta:last") (atF i (.sel 5))
  let push := fun (xs x : Form) => Form.comp pushed (.pair xs x)
  -- A tab has a stack of its own, which begins at its list and not at the root.
  let canonical := fun (p : Form) => Form.cond (.cond (isEmpty p) (.const F)
      (binary "member" (listF [atF 1 p]) (.comp (.alpha (.sel 2)) (.sel 2)))) (.comp (.prim "tl") (.comp trail p)) (.comp trail p)
  -- What stands beside the page: ⟨the resource on the left, ⟨the left stack, the right stack⟩⟩.
  let fromRight := both (binary "eq" (atF 1 (.sel 5)) (text "detail")) (neg (isEmpty (atF 3 (.sel 5))))
  let isList := binary "member" (.comp (value 2) (.sel 2)) (.const (.q [.a "collection", .a "prefix"]))
  let stays := listF [read (last 2), listF [atF 2 (.sel 5), .cond fromRight (push (atF 3 (.sel 5)) p) (listF [p])]]
  let moves := Form.comp (.cond isList (listF [.sel 2, .sel 3]) (.sel 4))
    (listF [.sel 1, read (last 3), listF [push (atF 2 (.sel 5)) (last 3), listF [p]], stays])
  let beside := Form.cond single (listF [empty, listF [.cond (isEmpty (.sel 5)) (canonical p) (push (atF 2 (.sel 5)) p), empty]])
    (.cond (isEmpty (.sel 5)) (listF [read (parent p), listF [canonical (parent p), listF [p]]])
      (.cond (binary "eq" p (last 2)) (listF [empty, listF [atF 2 (.sel 5), empty]])
        (.cond (both fromRight (neg (binary "member" p (atF 3 (.sel 5))))) moves stays)))
  let left := Form.cond starts (listF [empty, listF [canonical p, empty]]) beside
  let receipt := Form.cond (binary "gt" (ofCall (.prim "length")) (num 3)) (atF 4 (.sel 1)) empty
  -- Over ⟨the call, the page⟩: ⟨entry, the list it leads to⟩ of each list of an entity.
  let follow := Form.pair (.sel 2) (.comp (.prim "verb:resource") (listF [ofCall dbF, atF 2 (.sel 1),
    listF [atF 2 (.sel 2), ofCall openedAt]]))
  let held := Form.cond (binary "eq" (.comp (value 2) (.sel 2)) (text "item"))
    (.comp (.alpha follow) (binary "distl" (.sel 1) (.comp (.filter (neg (isEmpty (.sel 2)))) (.comp (entries) (.sel 2))))) empty
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (isEmpty (atF 1 (.sel 4))) (.sel 1) (atF 1 (.sel 4)), .sel 5, .sel 6,
      .comp held (.pair (.sel 7) (.sel 1)), atF 2 (.sel 4)])
    -- Only the host can supply the already authorized post-submit
    -- projection. Client arguments are nested under operand three.
    (.comp (listF [.cond (binary "gt" (ofCall (.prim "length")) (num 4)) (atF 5 (.sel 1)) (read p),
        .sel 4, ofCall (argF 4), left, receipt, .sel 2, .sel 1])
      (.comp (listF [.sel 1, .sel 2, path, widths, came]) (.pair (.prim "id") lists)))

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
