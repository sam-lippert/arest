import LambdaHost.Core.Rebuild
import LambdaHost.Core.NavGrant

/-! # The words of a fact type

A fact type is declared in its primary reading, and an alternate reading says the same roles in an order of its own. No
table, rule or constraint is made from an alternate, and the roles stay as the primary reading has them. So a compile
holds what the alternates say apart from every other definition: their facts beside the loose ones (Loose), the readings
that say speaks in a table of its own (Serve.sayNamed_run), and the grants that name a fact type by one in another
(NavPolicy.projected_apart). Where the readings of two compiles differ in alternates alone, those are written again, and
the store is given the facts that are new and rid of those that are gone.

What a compile makes of the alternates is made here from the model with its primary readings alone and the alternates as
the sentences say them, so that the next compile makes it in the same way. The census takes that way only after a compile
where both agreed. -/

namespace Core.Worded
open Verbalization (Words BReading)

/-- The alternate readings of each fact type: the roles in the order of each, counted from 0 as the primary reading has
them, and its text. -/
abbrev Alternates := Std.HashMap String (List (List Nat × String))

/-- What the i-th alternate reading of a fact type is called (seedProjection). -/
def called (k : String) (i : Nat) : String := k ++ ".alt." ++ toString (i + 1)

/-- The facts that declare the alternate readings of a fact type. -/
def facts (k : String) (alts : List (List Nat × String)) : List Fact :=
  (alts.mapIdx fun i (order, text) =>
    let id := called k i
    (hasReading, [k, id]) :: placement id (order.map fun j => k ++ "." ++ toString (j + 1)) ++
      [(Bootstrap.textOf, [id, text]), (Bootstrap.uses, [id, "p" ++ k])]).flatten

/-- Whether a fact is one of those: it is about a reading that is called as an alternate is. -/
def isAlternate (f : Fact) : Bool :=
  let about := if f.1 == hasReading then f.2[1]? else if f.1 == atPos then f.2[2]?
    else if f.1 == Bootstrap.textOf || f.1 == Bootstrap.uses then f.2[0]? else none
  about.any fun id => (id.splitOn ".alt.").length == 2

#guard (facts "ASendsB" [([1, 0], "B is sent by A")]).all isAlternate
#guard !isAlternate (hasReading, ["ASendsB", "ASendsB.primary"])

/-- The model with the primary reading of each fact type alone. -/
def primary (m : Bootstrap.Model) : Bootstrap.Model :=
  { m with
    schema := { m.schema with fts := m.schema.fts.map ({ · with alts := [] }) }
    speech := m.speech.map fun ft => { ft with readings := ft.readings.take 1 } }

/-- The model with these alternate readings beside the primary ones. -/
def worded (m : Bootstrap.Model) (alts : Alternates) : Except String Bootstrap.Model := do
  let pairs ← (m.schema.fts.zip m.speech).mapM fun (f, ft) => do
    let own := alts.getD f.name []
    let named := own.mapIdx fun i (order, text) => (called f.name i, order, text)
    let more ← named.mapM fun (id, order, text) => Bootstrap.templateOf f.name ft.players id order text
    return ({ f with alts := named.map fun (id, order, _) => (id, order.map fun j => ((f.roles.map Prod.fst).getD j "")) },
      { ft with readings := ft.readings.take 1 ++ more })
  return { m with schema := { m.schema with fts := pairs.map Prod.fst }, speech := pairs.map Prod.snd }

/-- The text of the primary reading of each fact type, to its name. -/
def primaries (m : Bootstrap.Model) : Std.HashMap String String :=
  m.speech.foldl (fun h ft => match ft.readings with
    | t :: _ => h.insert (" ".intercalate (Verbalization.render ft t).words) ft.name
    | [] => h) {}

/-- What the alternates of each fact type are referred to by, but by what its primary reading is. -/
def texts (m : Bootstrap.Model) : Std.HashMap String (List String) :=
  m.speech.foldl (fun h ft => match ft.readings.map (Verbalization.render ft) with
    | first :: more@(_ :: _) =>
      let own := Bootstrap.referredBy first.words
      h.insert ft.name (eraseDupsH ((more.flatMap fun r => Bootstrap.referredBy r.words).filter (!own.contains ·)))
    | _ => h) {}

/-- The fact types that are probed for each view, each by its own name, with the operation asked. -/
abbrev Spots := List ((String × String) × List (String × String))

def spots (isFactType : String → Bool) (rows : List ((String × String) × List Serve.NavPolicy.Request)) : Spots :=
  (rows.map fun x => (x.1, x.2.filterMap fun (raw, k, op) => if raw == k && isFactType k then some (k, op) else none)).filter
    fun x => !x.2.isEmpty

/-- The alternate readings to probe for each view, beside the names. -/
def probed (at_ : Spots) (texts : Std.HashMap String (List String)) :
    List ((String × String) × List Serve.NavPolicy.Request) :=
  at_.filterMap fun x =>
    let rows := x.2.flatMap fun (k, op) => (texts.getD k []).map (·, k, op)
    if rows.isEmpty then none else some (x.1, rows)

/-- The definition that holds the readings that say speaks, and the one that holds the alternate readings to probe for a
view: the only two that are made from an alternate reading. -/
def sayings : String := "app:readings"
def spellings : String := "app:spellings"

/-- Some facts, each once, in an order of their own. -/
def ordered (fs : List Fact) : List Fact := (eraseDupsH fs).mergeSort Bootstrap.leRow

end Core.Worded
