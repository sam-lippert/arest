import Ast.Kinds
/-! The mapping (Halpin, Rmap): from the relations of the metamodel to those that FILE is to have, and the object of each fact type and
each type. A fact type with a uniqueness constraint on one role goes with the thing in that role, as columns of its
relation, and any other is a relation of its own.

    Unique       fact type, ⟨role, …⟩
    Mandatory    fact type, role
    Decided      fact type of one role: whether it holds is always told
    Rule         sentence of the constraint that supplies facts, fact type
    Constraint   sentence, necessary or obligatory
    Column       relation, place, name, whether it is of the key, whether it may be empty
    Default      relation, column, what stands there in a new row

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

/-- A name that is not used yet: a second and third column of the same name are told apart. -/
def unused (used : List Ob) (c : Ob) : Nat → Nat → Ob
  | 0, _ => c
  | more + 1, k => let name := if k < 2 then c else .ofText (c.shown ++ " " ++ (Ob.ofNat k).shown); if member name used then unused used c more (k + 1) else name
def numberedNames (used cs : List Ob) : List Ob :=
  (fold (fun (used, out) c => let name := unused used c 100 1; (name :: used, out ++ [name])) (used, ([] : List Ob)) cs).2
def addColumns (schema : Store) (t : Ob) (cs : List Ob) (key empty : Bool) : Store × List Ob :=
  let used := each (·.part 3) (schema.rows "Column" [(1, t)])
  let n := used.length
  let flag := fun (b : Bool) => Ob.ofText (if b then "T" else "F")
  fold (fun (schema, out) (i, c) => (schema.addRow "Column" (.ofList [t, .ofNat (n + i), c, flag key, flag empty]), out ++ [Ob.ofNat (n + i)]))
    (schema, []) (numbered (numberedNames used cs))
def oneOr (cs : List Ob) : Ob := match cs with | [c] => c | cs => .ofList cs

/-- The relation of a type, made when something first needs it: the first columns are what identifies it. -/
def tableOf (schema : Store) (t : Ob) : Store :=
  if !(schema.rows "Column" [(1, t)]).isEmpty then schema
  else (addColumns schema t (match schema.partsOf t with | [] => [t] | ps => ps) true false).1

/-- What identifies a thing of several parts is said by fact types too: ⟨fact type, the thing, its role, which part⟩ for one of those that a
uniqueness constraint over them all makes the identifier, as 'Room is in Building' with 'Room has RoomNr'. -/
def partOf (schema : Store) (f : Ob) : Option Ob :=
  let ts := schema.rolesOf f
  let one := fun (h : Nat) =>
    let t := typeAt' ts h
    let ps := schema.partsOf t
    let k := fold (fun k (i, p) => if p == typeAt' ts (3 - h) then i else k) 0 (numbered ps)
    let whole := fun (u : Ob) =>
      let p := u.part 1
      let keys := each (fun r => typeAt' (p.part 5).items r.number) (u.part 2).items
      !p.atomic && any (fun leg => leg.part 1 == f) (p.part 3).items && keys.length == ps.length && (fewer keys ps).isEmpty
    if ps.length < 2 || k == 0 || !any whole (schema.rows "Unique" []) then none else some (Ob.ofList [f, t, h, k])
  if ts.length != 2 then none else match one 1 with | some x => some x | none => one 2
where typeAt' (ts : List Ob) (i : Nat) : Ob := (drop (i - 1) ts).headD .nil

/-- Where the facts of a fact type go: ⟨fact, relation, ⟨column of each role, …⟩, ⟨column of its own, …⟩, fact type, flag⟩. A fact of one role
is a flag, Y where it holds. Where a constraint says that just one of it and others holds, there is always something to tell, so the column is
never empty: it has N where the fact does not hold. -/
def mapFact (schema : Store) (f : Ob) : Store × Ob :=
  let ts := schema.rolesOf f
  let h := hostRole schema f ts
  match schema.rows "Objectifies" [(2, f)] with
  | r :: _ => (tableOf schema (r.part 1), .ofList ["fact", r.part 1, .ofList (upTo ts.length), .nil, f, .nil])
  | [] => if h == 0 then
    let key := match schema.rows "Unique" [(1, f)] with | r :: _ => (r.part 2).items | [] => upTo ts.length
    let (schema, cols) := fold (fun (schema, out) (i, t) =>
      let (schema, cs) := addColumns schema f (schema.width t) (member (.ofNat i) key) false
      (schema, out ++ [oneOr cs])) (schema, []) (numbered ts)
    (schema, .ofList ["fact", f, .ofList cols, .nil, f, .nil])
  else
    let player := (drop (h - 1) ts).headD .nil
    let t := schema.root player
    let schema := tableOf schema t
    let keys := oneOr (upTo (match schema.partsOf t with | [] => 1 | ps => ps.length))
    let name := columnName schema f h ts
    match ts with
    | [_] =>
      let decided := !(schema.rows "Decided" [(1, f)]).isEmpty && player == t
      let (schema, own) := addColumns schema t [name] false (!decided)
      let schema := if decided then fold (fun schema c => schema.addRow "Default" (.ofList [t, c, "N"])) schema own else schema
      (schema, .ofList ["fact", t, .ofList [keys], .ofList own, f, "Y"])
    | _ =>
      let must := !(schema.rows "Mandatory" [(1, f), (2, .ofNat h)]).isEmpty && player == t
      let other := (drop (2 - h) ts).headD .nil
      let (schema, own) := addColumns schema t (match schema.width other with | [_] => [Ob.ofText name] | ps => ps) false (!must)
      (schema, .ofList ["fact", t, .ofList (if h == 1 then [keys, oneOr own] else [oneOr own, keys]), .ofList own, f, .nil])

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

/-- The definitions, each with its name. -/
def cells (w : World) : List (Ob × Ob) := zip w.d.names w.d.values

/-- What reads a leg: under the name that the leg starts with, ⟨what depends on it, how a fact there names what is concerned⟩. -/
def feed (cell : Store) (w : World) (legs vs : List Ob) (what : List Ob) : Store :=
  fold (fun cell leg =>
    let x := Ob.ofList (what ++ [positions vs leg.items.tail])
    if member x (cell.at' (leg.part 1)).items then cell else cell.push (leg.part 1) x) cell (gather (readsOf w 50) legs)
/-- Which facts and types a change of others may change, by the paths that give them. -/
def feedsOf (w : World) : Store :=
  fold (fun s (n, o) => if !Text.same o.kind "any" then s else
    fold (fun s x => if Text.same x.kind "rule" then feed s w (x.part 3).items (x.part 2).items [n] else s) s o.items.tail) .empty (cells w)
/-- Every constraint with each of its denials that may find something: ⟨constraint, which of its denials, denial⟩. -/
def denials (w : World) : List Ob :=
  gather (fun r => pick (fun (j, dn) => if byDefinition w dn then none else some (Ob.ofList [r.part 1, .ofNat j, dn])) (numbered (asks (w.look (r.part 1)) w)))
    (w.schema.rows "Constraint" [])
/-- Which denials of which constraints it concerns. -/
def checksOf (w : World) : Store :=
  fold (fun s x => let dn := x.part 3; feed s w (dn.part 2).items (upTo (dn.part 1).number) [x.part 1, x.part 2]) .empty (denials w)

/-- Where the facts of a name are, each place as ⟨fact, …⟩. -/
def places (o : Ob) : List Ob :=
  if Text.same o.kind "fact" then [o] else if Text.same o.kind "any" then keep (fun x => Text.same x.kind "fact") o.items.tail
  else if Text.same o.kind "type" then each (fun p => Ob.ofList ["fact", p.part 1, .ofList [p.part 2], .ofList [p.part 3], .nil, p.part 4]) o.items.tail else []
/-- What a row of a relation says, as ⟨relation, name, ⟨fact, …⟩⟩: the fact of each fact type that is stated there, and what is of a type by it.
Of what is not stated, only what something reads. -/
def entries (w : World) (read : Ob → Bool) : List Ob :=
  gather (fun (n, o) => gather (fun x => if (x.part 5).isNil && !read n then [] else [Ob.ofList [x.part 2, n, x]]) (places o)) (cells w)
def tablesOf (w : World) (read : Ob → Bool) : Store := fold (fun s x => s.push (x.part 1) (.ofList [x.part 2, x.part 3])) .empty (entries w read)

/-- The state D of an app with these definitions, before anything is stated. Its cells are DEFS, the definitions, with one for each type and fact
type; SCHEMA, the relations of the metamodel; TABLES, with what a row of each relation says; FEEDS and CHECKS, with what reads each fact type
and type, which leads to other facts and to constraints; and FILE, the relations of the population. -/
def stateOf (w : World) : Store :=
  let feeds := feedsOf w
  let checks := checksOf w
  fold (fun (s : Store) (n, x) => s.store n (.ofStore x)) .empty
    [("DEFS", w.d), ("SCHEMA", w.schema), ("TABLES", tablesOf w fun n => feeds.has n || checks.has n), ("FEEDS", feeds), ("CHECKS", checks), ("FILE", .empty)]

/-! ### From the schema to the definitions -/

/-- The paths that give the facts of a fact type, by the sentences that supply them. -/
def rulesFor (schema d : Store) (f : Ob) : List Ob := each (fun r => (supplies (d.at' (r.part 1))).part 2) (schema.rows "Rule" [(2, f)])
/-- Each fact type with where its facts go, and with its rules. -/
def layFacts (schema d : Store) (parts : List Ob) : Store × Store :=
  fold (fun (schema, d) row =>
    let f := row.part 1
    let rs := rulesFor schema d f
    if isDerived (row.part 2) || any (fun p => p.part 1 == f) parts then (schema, d.store f (.ofList ("any" :: rs)))
    else
      let (schema, o) := mapFact schema f
      (schema, d.store f (if rs.isEmpty then o else .ofList ("any" :: o :: rs)))) (schema, d) (schema.rows "Fact Type" [])
/-- One more place where something is of a type. -/
def addPlace (types : Store) (t x : Ob) : Store := if member x (types.at' t).items then types else types.push t x
/-- What is of each type, as ⟨relation, column, own column, flag⟩: what plays a role of it or of a type below it. -/
def layPlaces (schema d : Store) : Store :=
  fold (fun (s : Store) row =>
    let o := home (d.at' (row.part 1))
    if o.isNil then s else
      let own := ownColumn o
      fold (fun s (t, c) => fold (fun s u =>
        -- every row of a relation is of the type that it is made for, and of a subtype where it says something of it
        addPlace s u (.ofList (if o.part 2 == u || own.isNil then [o.part 2, c, .nil, .nil] else [o.part 2, c, own, o.part 6]))) s (schema.claims t)) s (zip (schema.rolesOf (row.part 1)) (o.part 3).items)) .empty (schema.rows "Fact Type" [])
/-- A part of what identifies a thing, as the fact type says that has it, and as something of the part's type. -/
def layParts (schema d types : Store) (parts : List Ob) : Store × Store :=
  fold (fun ((d, types) : Store × Store) x =>
    let piece := fun (p : Ob) => (p.part 2).part (x.part 4).number
    let ps := (types.at' (x.part 2)).items
    let part := (drop ((x.part 4).number - 1) (schema.partsOf (x.part 2))).headD .nil
    (d.store (x.part 1) (.ofList ("any" :: each (fun p =>
        .ofList ["fact", p.part 1, .ofList (if x.part 3 == (1 : Ob) then [p.part 2, piece p] else [piece p, p.part 2]), .ofList [p.part 3], .nil, p.part 4]) ps)),
      fold (fun s p => fold (fun s u => addPlace s u (.ofList [p.part 1, piece p, p.part 3, p.part 4])) s (schema.claims part)) types ps)) (d, types) parts
/-- Each type with what is of it, or with its definition, and then 'playing' with its name has what plays a role of it. -/
def layTypes (schema d types : Store) (defined : Ob → Bool) : Store :=
  fold (fun (d : Store) row =>
    let t := row.part 1
    let o := Ob.ofList ("type" :: (types.at' t).items)
    if defined t then
      ((d.store t (match rulesFor schema d t with
        | [] => .ofList ["type", .ofList [t, .ofList (upTo (schema.partsOf t).length), .nil, .nil]]
        | rs => .ofList ("any" :: rs))).store (playing t) o).store (asDefined t) (.ofList ["mandatory", playing t, .ofList [t, 1]])
    else d.store t o) d (schema.rows "Object Type" [])

/-- From the relations of the metamodel, and the constraints under their sentences, to the definitions of the app: where the facts of each
fact type are or which paths give them, and what is of each type. -/
def layout (d schema : Store) : World :=
  let parts := pick (fun row => partOf schema (row.part 1)) (schema.rows "Fact Type" [])
  let (schema, d) := layFacts schema d parts
  let (d, types) := layParts schema d (layPlaces schema d) parts
  let objects := schema.rows "Objectifies" []
  let defined := fun (t : Ob) => !(schema.rows "Rule" [(2, t)]).isEmpty || any (fun r => r.part 1 == t) objects
  let d := layTypes schema d types defined
  let schema := fold (fun schema row => if defined (row.part 1) then schema.addRow "Role" (.ofList [playing (row.part 1), 1, row.part 1]) else schema) schema (schema.rows "Object Type" [])
  { d, schema, file := .empty, old := .empty }

end Ast
