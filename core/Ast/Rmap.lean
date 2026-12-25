import Ast.Kinds
/-! The mapping (Halpin, Rmap): from the relations of the metamodel to those that FILE is to have, and the object of each fact type and
each type. A fact type with a uniqueness constraint on one role goes with the thing in that role, as columns of its
relation, and any other is a relation of its own.

    Unique       fact type, ⟨role, …⟩
    Mandatory    fact type, role
    Rule         sentence, fact type
    Constraint   sentence, necessary or obligatory
    Column       relation, place, name, whether it is of the key, whether it may be empty

A type with a definition of its own has what the definition gives, and 'playing' with its name is whatever plays a role of it. -/
namespace Ast
open Sq

/-- The names of the parts that identify a type, one for each column. -/
def Cells.width (schema : Store) (t : Ob) : List Ob := let ps := schema.partsOf t; if ps.length < 2 then [t] else ps

/-- The role whose player has a fact at most once and gets it as columns, or 0. -/
def hostRole (schema : Store) (f : Ob) (ts : List Ob) : Nat :=
  if ts.length == 1 then 1 else
    let rs := pick (fun r => match (r.part 2).items with | [k] => some k | _ => none) (schema.rows "Unique" [(1, f)])
    if ts.length != 2 then 0 else match rs with
      | [] => 0
      | [r] => r.number
      | r :: _ =>
        let must := keep (fun k => !(schema.rows "Mandatory" [(1, f), (2, k)]).isEmpty) (distinct rs)
        let things := keep (fun k => !schema.isValue ((drop (k.number - 1) ts).headD .nil)) (distinct rs)
        match must, things with
        | [k], _ => k.number
        | _, k :: _ => k.number
        | _, _ => r.number

/-- The top of the types above one: what a subtype has goes with its supertype. -/
def Cells.root (schema : Store) (t : Ob) : Ob := (last? (schema.lineOf t)).getD t

/-- The words of a reading that tell what a column holds: without the thing that has it, and without the verb where the rest says
it. -/
def columnName (schema : Store) (f : Ob) (host : Nat) (ts : List Ob) : String :=
  let words := match schema.rows "Reading" [(2, f)] with | r :: _ => Text.split (r.part 1).shown " " | [] => []
  let said := fold (fun (s : List String × Nat) w =>
    if Text.same w "_" then (if s.2 == host then s.1 else s.1 ++ [((drop (s.2 - 1) ts).headD .nil).shown], s.2 + 1) else (s.1 ++ [w], s.2)) ([], 1) words
  let ws := match said.1 with
    | v :: rest => if !rest.isEmpty && any (Text.same v) ["has", "is", "was"] then rest else said.1
    | [] => []
  Text.join " " ws

def addColumns (schema : Store) (t : Ob) (cs : List Ob) (key empty : Bool) : Store × List Ob :=
  let n := (schema.rows "Column" [(1, t)]).length
  let flag := fun (b : Bool) => Ob.ofText (if b then "T" else "F")
  fold (fun (schema, out) (i, c) => (schema.addRow "Column" (.ofList [t, .ofNat (n + i), c, flag key, flag empty]), out ++ [Ob.ofNat (n + i)])) (schema, []) (numbered cs)
def oneOr (cs : List Ob) : Ob := match cs with | [c] => c | cs => .ofList cs

/-- The relation of a type, made when something first needs it: the first columns are what identifies it. -/
def tableOf (schema : Store) (t : Ob) : Store :=
  if !(schema.rows "Column" [(1, t)]).isEmpty then schema
  else (addColumns schema t (match schema.partsOf t with | [] => [t] | ps => ps) true false).1

/-- A second and third of the same name are told apart. -/
def numberedNames (ts : List Ob) : List Ob :=
  (fold (fun (out, seen) t =>
    let k := (keep (· == t) seen).length
    (out ++ [if k == 0 then t else .ofText (t.shown ++ " " ++ (Ob.ofNat (k + 1)).shown)], seen ++ [t])) (([] : List Ob), ([] : List Ob)) ts).1

/-- Where the facts of a fact type go: ⟨fact, relation, ⟨column of each role, …⟩, ⟨column of its own, …⟩⟩. -/
def mapFact (schema : Store) (f : Ob) : Store × Ob :=
  let ts := schema.rolesOf f
  let h := hostRole schema f ts
  match schema.rows "Objectifies" [(2, f)] with
  | r :: _ => (tableOf schema (r.part 1), .ofList ["fact", r.part 1, .ofList (upTo ts.length), .nil])
  | [] => if h == 0 then
    let key := match schema.rows "Unique" [(1, f)] with | r :: _ => (r.part 2).items | [] => upTo ts.length
    let names := numberedNames ts
    let (schema, cols) := fold (fun (schema, out) (i, (t, name)) =>
      let (schema, cs) := addColumns schema f (match schema.width t with | [_] => [name] | ps => ps) (member (.ofNat i) key) false
      (schema, out ++ [oneOr cs])) (schema, []) (numbered (zip ts names))
    (schema, .ofList ["fact", f, .ofList cols, .nil])
  else
    let player := (drop (h - 1) ts).headD .nil
    let t := schema.root player
    let schema := tableOf schema t
    let keys := oneOr (upTo (match schema.partsOf t with | [] => 1 | ps => ps.length))
    let must := !(schema.rows "Mandatory" [(1, f), (2, .ofNat h)]).isEmpty && player == t
    let name := columnName schema f h ts
    match ts with
    | [_] =>
      let (schema, own) := addColumns schema t [name] false true
      (schema, .ofList ["fact", t, .ofList [keys], .ofList own])
    | _ =>
      let other := (drop (2 - h) ts).headD .nil
      let (schema, own) := addColumns schema t (match schema.width other with | [_] => [Ob.ofText name] | ps => ps) false (!must)
      (schema, .ofList ["fact", t, .ofList (if h == 1 then [keys, oneOr own] else [oneOr own, keys]), .ofList own])

/-! ### The cells of an app -/

/-- Something added to the sequence that a cell holds. -/
def Cells.push (s : Store) (k x : Ob) : Store := s.store k (.ofList ((s.at' k).items ++ [x]))
def isDerived (mark : Ob) : Bool := mark.is "*" || mark.is "**"

/-- The name of what plays a role of a type that has a definition, and of the constraint that all of it is as defined. -/
def playing (t : Ob) : Ob := .ofText ("playing " ++ t.shown)
def asDefined (t : Ob) : Ob := .ofText ("playing " ++ t.shown ++ " as defined")

/-- The types that something is said to be where it plays a role of `t`: `t` and those above it, up to one with a definition, which says itself
what is above it. -/
def Cells.claims (schema : Store) (t : Ob) : List Ob :=
  let defined := fun (t : Ob) => !(schema.rows "Rule" [(2, t)]).isEmpty
  let rec go : Nat → List Ob → List Ob → List Ob
    | 0, _, seen => seen
    | _, [], seen => seen
    | k + 1, t :: ts, seen => if member t seen then go k ts seen else go k (if defined t then ts else ts ++ schema.above t) (seen ++ [t])
  go 100 [t] []

/-- Where each variable stands in a leg, and the constant φ for one that does not. A change of a fact gives a way by it. -/
def positions (vs ts : List Ob) : Ob :=
  .ofList (each (fun v => if v.atomic then (match keep (fun (_, t) => t == v) (numbered ts) with | (i, _) :: _ => Ob.ofNat i | [] => .ofList ["CONST", .nil]) else v) vs)

/-- What reads a leg: under the name that the leg starts with, ⟨what depends on it, how a fact there names what is concerned⟩. -/
def feed (cell : Store) (w : World) (legs vs : List Ob) (what : List Ob) : Store :=
  fold (fun cell leg =>
    let x := Ob.ofList (what ++ [positions vs leg.items.tail])
    if member x (cell.at' (leg.part 1)).items then cell else cell.push (leg.part 1) x) cell (gather (readsOf w 50) legs)

/-- From the relations of the metamodel, and the rules and constraints under their sentences, to the state D of the app. Its cells are DEFS,
the definitions, with one for each type and fact type; SCHEMA, the relations of the metamodel; FEEDS and CHECKS, with what reads each fact
type, which leads to other facts and to constraints; and FILE, the relations of the population. -/
def layout (d schema : Store) : Store :=
  let facts := schema.rows "Fact Type" []
  let rulesOf := fun (f : Ob) => each (·.part 1) (schema.rows "Rule" [(2, f)])
  -- the facts that are stated, each where it goes
  let (schema, d) := fold (fun (schema, d) row =>
    let f := row.part 1
    let rs := rulesOf f
    if isDerived (row.part 2) then (schema, d.store f (.ofList ("any" :: rs)))
    else
      let (schema, o) := mapFact schema f
      (schema, d.store f (if rs.isEmpty then o else .ofList ("any" :: o :: rs)))) (schema, d) facts
  let w : World := { d, schema, file := .empty, old := .empty }
  -- a type is what plays a role of it or of a type below it
  let types := fold (fun (s : Store) row =>
    let o := home (w.look (row.part 1))
    if o.isNil then s else
      -- every row of a relation is of the type that it is made for, and of a subtype where it says something of it
      fold (fun s (t, c) => fold (fun s u =>
        let x := Ob.ofList (if o.part 2 == u || (o.part 4).isNil then [o.part 2, c] else [o.part 2, c, (o.part 4).part 1])
        if member x (s.at' u).items then s else s.push u x) s (schema.claims t)) s (zip (schema.rolesOf (row.part 1)) (o.part 3).items)) .empty facts
  let objects := schema.rows "Objectifies" []
  let types := fold (fun (s : Store) r => s.push (r.part 1) (.ofList [r.part 1, .ofList (upTo (schema.partsOf (r.part 1)).length)])) types objects
  let defined := fun (t : Ob) => !(rulesOf t).isEmpty
  let d := fold (fun (d : Store) row =>
    let t := row.part 1
    let o := Ob.ofList ("type" :: (types.at' t).items)
    if defined t then ((d.store t (.ofList ("any" :: rulesOf t))).store (playing t) o).store (asDefined t) (.ofList ["mandatory", playing t, .ofList [t, 1]])
    else d.store t o) d (schema.rows "Object Type" [])
  let schema := fold (fun schema row => if defined (row.part 1) then schema.addRow "Role" (.ofList [playing (row.part 1), 1, row.part 1]) else schema) schema (schema.rows "Object Type" [])
  let w := { w with d, schema }
  let feeds := fold (fun s row => let r := w.look (row.part 1); feed s w (r.part 3).items (r.part 2).items [row.part 2]) .empty (schema.rows "Rule" [])
  let checks := fold (fun s row => fold (fun s (j, dn) =>
    feed s w (dn.part 2).items (upTo (dn.part 1).number) [row.part 1, .ofNat j]) s (numbered (asks (w.look (row.part 1)) w))) .empty (schema.rows "Constraint" [])
  -- the types that something asks for change with the facts whose roles they play, and one that is a fact with it
  let read := fun (u : Ob) => let u := if defined u then playing u else u; if checks.has u || feeds.has u then [u] else []
  let feeds := fold (fun s row =>
    if (home (w.look (row.part 1))).isNil then s else
      fold (fun s (i, t) => fold (fun s u => s.push (row.part 1) (.ofList [u, .ofList [.ofNat i]])) s (gather read (schema.claims t))) s (numbered (schema.rolesOf (row.part 1)))) feeds facts
  let feeds := fold (fun s r => fold (fun s u => s.push (r.part 2) (.ofList [u, "id"])) s (read (r.part 1))) feeds objects
  fold (fun (s : Store) (n, x) => s.store n (.ofStore x)) .empty [("DEFS", d), ("SCHEMA", schema), ("FEEDS", feeds), ("CHECKS", checks), ("FILE", .empty)]

end Ast
