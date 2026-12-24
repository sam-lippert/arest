import LambdaHost.Core.Guard
import LambdaHost.Core.GuardGroups

/- The two guard relations stay in the population. A change to a guard
therefore takes effect without rebuilding a machine or its routes. -/
namespace Core.Serve.Guard

def permits (P : List Fact) (tr : String) (event : Fact) : Bool :=
  holds (groups P tr) event P

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def atF (n : Nat) (x : Form) := Form.comp (.sel n) x
private def mapF (f xs : Form) := Form.comp (.alpha f) xs
private def nilF := Form.const (.q [])
private def uniq := op "dedup"
private def idx (k : Form) (i : Nat) := Form.pair k (.const (.n i))

/-- Over ⟨database, transition ids⟩. Follow only the two roles that
declare the guard. Missing references must leave the attachment intact. -/
def declarationsWith (names : List String) (reader : Form) : Form :=
  if !names.contains attaches then nilF else
  let read (name : String) (i : Nat) (ids : Form) :=
    .comp reader (.pair (.sel 1) (bin "distl" (idx (.const (.a name)) i) ids))
  let guards := read attaches 2 (.sel 2)
  if !names.contains references then guards else
    .comp (bin "concat" (.sel 2) (read references 1 (uniq (mapF (.sel 2) (.sel 2)))))
      (.pair (.sel 1) guards)

def declarationsF (names : List String) : Form := declarationsWith names (.prim "app:roles")

/-- ⟨reference keys, event players⟩ to every distinct role-one probe.
Only mapped fact types can have stored witnesses. -/
def probesF (names : List String) : Form :=
  let mapped := Form.filter (bin "member" (.prim "id") (.const (atoms names)))
  let keys := mapF (idx (.prim "id") 1) (.comp mapped (uniq (.sel 1)))
  op "concat" (mapF (.prim "distl") (bin "distr" keys (uniq (.sel 2))))

/-- ⟨database, declarations, transition, partial event⟩. Only players
already supplied by the route may witness a guard when offering it. -/
def offerWith (names : List String) (reader : Form) : Form :=
  let groups := Form.comp groupsF (.pair (.sel 2) (.sel 3))
  -- ⟨database, groups, event⟩
  let probes := Form.comp (probesF names) (.pair (op "concat" (.sel 2)) (op "tl" (.sel 3)))
  let answer := Form.comp holdsF (listF [.sel 2, .sel 3, .comp reader (.pair (.sel 1) probes)])
  .comp (.cond (op "null" (.sel 2)) (.const T) answer) (listF [.sel 1, groups, .sel 4])

def offeredF (names : List String) : Form := offerWith names (.prim "app:roles")

/-- On ⟨keyed population, references⟩, load only the referenced
relations. No row from a different event can supply an event player. -/
private def rowsF : Form :=
  op "concat" (mapF (.prim "theta:at_key") (bin "distr" (uniq (.sel 2)) (.sel 1)))

/-- On ⟨a population keyed by fact type, events⟩, the events that meet every guard of the transition. Filter events
*before* projecting the subject. Multiple events for one subject cannot pool their witnesses. -/
def permittedF (tr : String) : Form :=
  let rows (key : String) := bin "theta:at_key" (.const (.a key)) (.prim "id")
  let decls := bin "concat" (rows attaches) (rows references)
  let groups := Form.comp groupsF (.pair decls (.const (.a tr)))
  -- ⟨index, groups, events⟩
  let witnesses := Form.comp rowsF (.pair (.sel 1) (op "concat" (.sel 2)))
  let ok := Form.comp holdsF (listF [atF 1 (.sel 1), .sel 2, atF 2 (.sel 1)])
  let valid := mapF (.sel 2) (.comp (.filter ok)
    (bin "distl" (.pair (.sel 2) witnesses) (.sel 3)))
  .comp (.cond (op "null" (.sel 2)) (.sel 3) valid) (listF [.sel 1, .comp groups (.sel 1), .sel 2])

end Core.Serve.Guard
