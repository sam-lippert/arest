import LambdaHost.Core.Resource
import LambdaHost.Core.FieldDesign

/- The fields of an entity's page. A page shows an entity as its fields, each by its type: what the field is called, the
data type and the control of its value, the value, and the page of the entity that the value names. A fact that a
uniqueness holds to one value is a field with that value, a fact of one role is a field that is on, and a role that the
entity plays in many facts is a field of many values, which stand in a list of their own. Everything that draws a page
reads the same fields, so none of them has to tell from a reading what a fact says of the entity. -/
namespace Core.Serve.EntityFields
open Verbalization (Words)

private def text (s : String) := Form.const (.a s)
private def empty := Form.const (.q [])
private def atF (n : Nat) (f : Form) := Form.comp (.sel n) f
private def val (n : Nat) (f : Form) := atF 2 (atF n f)
private def unary (op : String) (x : Form) := Form.comp (.prim op) x
private def bin (op : String) (x y : Form) := unary op (.pair x y)
private def keep (pred rows : Form) := Form.comp (.filter pred) rows
private def project (f rows : Form) := Form.comp (.alpha f) rows
private def isEmpty := unary "null"
private def neg_ := unary "not"
private def cat := bin "cat"

/-- A reading as a page says it, without the hyphens that bind a word to a role. -/
def plain (reading : String) : String :=
  " ".intercalate (((reading.replace "- " " ").splitOn " ").filter (· != ""))

/-- The noun of a value with the word that a hyphen binds to it: `Price Amount` for `has price- Amount` (Halpin 2001, section
3.3). -/
def bound (reading : String) (n : Words) : Option String :=
  let noun := " ".intercalate n
  match reading.splitOn ("- " ++ noun) with
  | [said, ""] => (((said.splitOn " ").filter (· != "")).getLast?).map fun w => (w.replace "-" " ").capitalize ++ " " ++ noun
  | _ => none

/-- What a reading says of the entity in its role i beside its own noun: `Placed by Customer` for `Order was placed by
Customer`, and `Note is about` where it is the Order that a Note is about. Where the roles before it have one of the same
type, the reading begins with the other: `Plan upgrades to` is said of the plan that is upgraded to. And where the reading
ends with another of that type, it is given whole. -/
def beside (reading : String) (ns : List Words) (i : Nat) : String :=
  let n := ns.getD i []
  let noun := " ".intercalate n
  let whole := plain reading
  if whole.startsWith (noun ++ " ") && !(ns.take i).contains n then
    let rest := (whole.drop (noun.length + 1)).toString
    (["has ", "is ", "was "].foldl (fun r w => if r.startsWith w then (r.drop w.length).toString else r) rest).capitalize
  else if whole.endsWith (" " ++ noun) && !(ns.drop (i + 1)).contains n then (whole.take (whole.length - noun.length - 1)).toString
  else whole

#guard beside "Order was placed by Customer" [["Order"], ["Customer"]] 0 == "Placed by Customer"
#guard beside "Note is about Order" [["Note"], ["Order"]] 1 == "Note is about"
#guard beside "Plan upgrades to Plan" [["Plan"], ["Plan"]] 0 == "Upgrades to Plan"
#guard beside "Plan upgrades to Plan" [["Plan"], ["Plan"]] 1 == "Plan upgrades to"
#guard beside "Sign tells Cause from Cause" [["Sign"], ["Cause"], ["Cause"]] 1 == "Sign tells Cause from Cause"
#guard beside "Sign tells Cause from Cause" [["Sign"], ["Cause"], ["Cause"]] 2 == "Sign tells Cause from"
#guard beside "Status leads to Status in Machine" [["Status"], ["Status"], ["Machine"]] 1 == "Status leads to Status in Machine"

/-- A field of the entities of a table: the fact type, or the page of the list that holds its values; the noun of the value,
none for a fact of one role; what the field is called; the place of its value in the fact; and the table of the entity that
the value names, where it names one. -/
structure Field where
  table : String
  key : String
  listed : Bool
  noun : Words
  label : String
  place : Nat
  names : String

/-- The fields of every entity. A field goes by the noun of its value, and by the word that a hyphen binds to that. One whose
values are of more roles goes by the noun of each, `Product · Quantity`. Where an entity, as any of its types, has two
fields of the same nouns, each goes by what its reading says of the entity. A fact that only says that an entity is of
another of its types, `Message is Reply`, is no field of it. What a field is
called follows from the readings alone, so it is the same for every entity and every caller. -/
def fieldsOf (m : Bootstrap.Mapping) (fts : List (String × List Words)) (readings : List (String × String))
    (across : List Bootstrap.Turned := m.turned fts) : List Field :=
  let says := Std.HashMap.ofList readings
  let paged := Bootstrap.items m.tables
  let up := Membership.linksOf m.links
  let fts := fts.filter fun (k, ns) => match ns with
    | [b, n] => k != String.join b ++ "Is" ++ String.join n || !((Membership.above up (" ".intercalate n)).contains (" ".intercalate b) ||
        (Membership.above up (" ".intercalate b)).contains (" ".intercalate n))
    | _ => true
  let types := Std.HashMap.ofList fts
  -- the fact type k, as an entity in role i says it on the page key, and the nouns that name it where no word is bound to one
  let said := fun (key k : String) (ns : List Words) (i : Nat) (listed : Bool) =>
    let others := (List.range ns.length).filter (· != i)
    let nouns := others.map (ns.getD · [])
    let reading := says.getD k k
    let t := (others.head?.map (m.player ns)).getD ""
    let words := nouns.map fun n => (bound reading n, " ".intercalate n)
    let free := words.all (·.1.isNone) && !nouns.isEmpty
    (({ table := m.player ns i, key, listed, noun := nouns.headD []
        label := if free || nouns.isEmpty then beside reading ns i else
          " · ".intercalate (words.map fun (w, n) => w.getD n)
        place := (others.head?.map (· + 1)).getD 0, names := if paged.contains t then t else "" } : Field),
      if free then nouns else [])
  let found := (fts.filterMap fun (k, ns) => do
      let i ← m.group k ns
      guard (ns.length ≤ 2)
      return said k k ns i false) ++
    ((Sql.ownFts m.group fts).map fun (k, ns) => said (m.own k) k ns 0 true) ++
    across.filterMap fun c => do
      let i ← c.roles.head?
      let ns ← types[c.fact]?
      return said c.name c.fact ns i true
  -- the other pages of an entity of a table, as its other types
  let kin := byKey (·.1) (Resource.kin m)
  let counts := found.foldl (fun h (f, nouns) => if nouns.isEmpty then h else
    (f.table :: ((kin.getD f.table []).map (·.2))).foldl (fun h t => h.insert (t, nouns) (h.getD (t, nouns) 0 + 1)) h)
    ({} : Std.HashMap (String × List Words) Nat)
  found.map fun (f, nouns) => if counts.getD (f.table, nouns) 0 != 1 then f else
    { f with label := " · ".intercalate (nouns.map fun n => " ".intercalate n) }

/-- What the fields that stand on an entity's own row are called, by their fact types. -/
def rowLabels (fields : List Field) : Std.HashMap String String :=
  Std.HashMap.ofList ((fields.filter (!·.listed)).map fun f => (f.key, f.label))

/-- What the fields of many values are called, by the pages of their lists. -/
def listLabels (fields : List Field) : List (String × String) :=
  (fields.filter (·.listed)).map fun f => (f.key, f.label)

/-- What identifies the entities of each page: the value type that the reference mode of its type names, or of the nearest type
above it that has one, and the type itself where none has. The parts of a reference scheme of more parts are fields by the
facts that say them. -/
def identifiers (m : Bootstrap.Mapping) (nouns : List Words) (design : List Fact) : List (String × String) :=
  let modes := Std.HashMap.ofList ((ofType design Bootstrap.refMode).filterMap fun
    | [n, mode] => some (n.splitOn " ", mode)
    | _ => none).reverse
  let paged := Bootstrap.items m.tables
  nouns.filterMap fun n => do
    guard (paged.contains (String.join n))
    let name := match (ancestors m.kinds n).findSome? (modes[·]?) with
      | some mode => if (Core.refParts mode).isEmpty then
          " ".intercalate (((mode.splitOn " ").filter (· != "")).map Core.undot) else " ".intercalate n
      | none => " ".intercalate n
    return (String.join n, name.capitalize)

/-- Over the page of an entity, its fields, each ⟨the fact type or the list, ⟨property, value⟩ …⟩, and first of them what
identifies it, under no name:
- its Text, which is what it is called; the Type of its values; its Control and the data type of its values;
- its Value, what the entity that the value names is Called, the Path of that entity's page, and the Rules that conclude it;
- or the List that holds its values, in place of a value.
A field whose value is the entity itself, as another of its types, says nothing of it and is left out. The page has been
held to what its caller may read, and a field says no more than the page does. -/
def fieldsF (m : Bootstrap.Mapping) (fts : List (String × List Words)) (readings : List (String × String))
    (design : List Fact) : Form :=
  let asked := FieldDesign.asked design
  let fields := fieldsOf m fts readings
  let said := fun (f : Field) => Obj.q ([.q [.a "Text", .a f.label]] ++
    (if f.noun.isEmpty then [] else [.q [.a "Type", .a (" ".intercalate f.noun)]]) ++
    FieldDesign.shown asked (" ".intercalate f.noun) f.noun.isEmpty f.key)
  let rows := Sql.keyed ((fields.filter (!·.listed)).map fun f => .q [.a f.key, said f, .n f.place, .a f.names])
  let types := eraseDupsH (fts.flatMap Prod.snd ++ m.links.map Prod.fst)
  let nouns := Std.HashMap.ofList (types.map fun n => (String.join n, " ".intercalate n))
  let ids := Sql.keyed ((identifiers m types design).map fun (t, n) =>
    .q [.a t, .q ([.q [.a "Text", .a n], .q [.a "Type", .a n]] ++ FieldDesign.shown asked n)])
  let others := ((Resource.kin m).map Prod.fst).eraseDups.map fun t =>
    Obj.q [.a t, .q [.q [.a "Text", .a (nouns.getD t t)], .q [.a "Type", .a (nouns.getD t t)]]]
  let lists := Sql.keyed (((fields.filter (·.listed)).map fun f => .q [.a f.key, said f]) ++ others)
  let under := fun (name : String) => Form.comp (.cond (.prim "null") empty (atF 2 (.sel 1)))
    (keep (bin "eq" (.sel 1) (text name)) (.prim "id"))
  let own := atF 2 (val 3 (.prim "id"))
  let identity := Form.comp (.cond (isEmpty (.sel 2)) empty
      (listF [.pair (text "") (cat (atF 2 (atF 1 (.sel 2))) (listF [.pair (text "Value") (.sel 1)]))]))
    (.pair own (bin "theta:at_key" (atF 1 (val 3 (.prim "id"))) (.const ids)))
  -- Over ⟨⟨its number, ⟨fact type, values⟩⟩, ⟨what is shown beside names, the addresses the page refers to, the rules, the entity⟩⟩.
  let fact := atF 2 (.sel 1)
  let row := bin "theta:at_key" (atF 1 fact) (.const rows)
  -- From here on over ⟨that, the field's row⟩.
  let ctx := fun (i : Nat) => atF i (atF 2 (.sel 1))
  let values := atF 1 (atF 2 (atF 2 (atF 1 (.sel 1))))
  let unary_ := bin "eq" (atF 3 (.sel 2)) (.const (.n 0))
  let value := Form.cond unary_ (text "T") (.cond (bin "eq" (atF 3 (.sel 2)) (.const (.n 1))) (.comp (.sel 1) values) (.comp (.sel 2) values))
  let called := keep (bin "eq" (.sel 1) (text "Called")) (.comp (.cond (.prim "null") empty (atF 2 (.sel 1)))
    (bin "theta:at_key" (atF 1 (.sel 2)) (ctx 1)))
  let address := listF [atF 4 (.sel 2), value]
  let path := Form.cond (bin "member" address (ctx 2)) (listF [.pair (text "Path") address]) empty
  let because := project (atF 2 (.sel 1)) (keep (bin "eq" (atF 1 (.sel 1)) (.sel 2)) (bin "distr" (ctx 3) (atF 1 (atF 1 (.sel 1)))))
  let rules := Form.comp (.cond (.prim "null") empty (listF [.pair (text "Rules") (.prim "id")])) because
  let itself := Form.cond (bin "eq" (atF 4 (.sel 2)) (text "")) (.const F) (bin "eq" value (ctx 4))
  let one := Form.comp (.cond (isEmpty (.sel 2)) empty (.comp (.cond itself empty
      (listF [.pair (atF 1 (.sel 2)) (unary "concat" (listF [atF 2 (.sel 2), listF [.pair (text "Value") value], called, path, rules]))]))
    (.pair (.sel 1) (atF 1 (.sel 2))))) (.pair (.prim "id") row)
  let numbered := bin "theta:zip" (unary "theta:iota" (unary "length" (val 6 (.prim "id")))) (val 6 (.prim "id"))
  let context := listF [bin "theta:keyed" (.const (.n 1)) (under "items"),
    project (.sel 2) (under "references"), under "explanations", own]
  let held := unary "concat" (project one (bin "distr" numbered context))
  let listed := project (.pair (atF 1 (.sel 1)) (cat (atF 2 (atF 1 (.sel 2)))
    (listF [.pair (text "List") (atF 2 (.sel 1))]))) (keep (neg_ (isEmpty (.sel 2))) (project (.pair (.prim "id") (bin "theta:at_key" (.sel 1) (.const lists)))
      (keep (neg_ (isEmpty (.sel 2))) (val 4 (.prim "id")))))
  let status := Form.comp (.cond (bin "eq" (.prim "id") (text "")) empty (listF [.pair (text "Status")
    (listF [.const (.q [.a "Text", .a "Status"]), .const (.q [.a "Type", .a "Status"]), .const (.q [.a "Control", .a "textbox"]),
      .pair (text "Value") (.prim "id")])])) (val 9 (.prim "id"))
  unary "concat" (listF [identity, status, held, listed])

/-- A page with the fields of its entity beside what it holds. A page of anything else stays as it is. -/
def fielded (m : Bootstrap.Mapping) (fts : List (String × List Words)) (readings : List (String × String))
    (design : List Fact) (read : Form) : Form :=
  .comp (.cond (bin "eq" (val 2 (.prim "id")) (text "item"))
    (unary "concat" (.pair (.prim "id") (listF [.pair (text "fields") (fieldsF m fts readings design)]))) (.prim "id")) read

end Core.Serve.EntityFields
