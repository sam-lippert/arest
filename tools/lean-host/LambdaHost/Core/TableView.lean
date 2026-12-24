import LambdaHost.Core.Rebuild
/-
THE RELATIONAL SCHEMA AS A DATABASE TAKES IT. Core.Sql maps the fact types to the tables the core stores a population
in, where the core judges the constraints and every value is text. Somebody who asks for the schema of their readings
wants the tables to say what a table can: each column's type, which columns are filled in every row, which are unique,
which values a column takes, and which hold the key of another table. What the tables cannot say is listed beside them,
each constraint in its own sentence.

Nothing here names a database. A column's type is a join over facts: its role's player, or the value type that
identifies the player, has a data type; that has an abstract SQL type (metamodel/core.md); and a dialect maps the
abstract type to its own and says which constraints it takes (the SQL dialects' readings). A dialect is added by stating
its facts.

A mandatory role is a column that is not null where its fact type is grouped into the object type's own table (Halpin
1989, 7.1). Where the object type is a subtype held in its supertype's table, the column is filled only in the rows of
the subtype, so it stays optional and the constraint is one of those the tables do not hold.
-/
namespace Core.TableView
open Verbalization (Words)

/-- A column: its name, its type, whether every row fills it, whether no two rows share a value, the values it takes
where they are listed, and the table whose key it holds. -/
structure Column where
  name : String
  type : String
  filled : Bool := false
  unique : Bool := false
  values : List String := []
  refers : Option String := none
deriving Repr, DecidableEq

/-- A table: its columns, its key, and the other lists of columns no two rows agree on. -/
structure Table where
  name : String
  columns : List Column
  key : List String
  unique : List (List String) := []
deriving Repr, DecidableEq

/-- The map a view is of, as the core groups it: each object type's table, each fact type's own name, the grouping, the
uniqueness constraints and the mandatory roles, the fact types and the reference tables. -/
structure Map where
  top : Words → Words
  own : String → String
  group : Grouping
  keys : List (String × List Nat)
  mandatory : List (String × Nat)
  fts : List (String × List Words)
  extra : List Words := []

/-- What a column's type is read from: each noun's data type, the value types that may identify an entity type, each
data type's abstract type, and each abstract type's name in the dialect. -/
structure Types where
  parents : List (Words × Words)
  dataType : Std.HashMap Words String
  mode : Std.HashMap Words (List Words)
  abstract : Std.HashMap String String
  native : Std.HashMap String String
  values : Std.HashMap Words (List String)
  /-- What the dialect takes beside tables and primary keys. -/
  takes : List String
  /-- The type of a value no data type is stated for, and that of a unary's column. -/
  text : String
  truth : String

/-- The words of a reference mode, no dot before them. -/
private def modeWords (m : String) : Words :=
  ((m.splitOn " ").map fun w => String.ofList (w.toList.dropWhile (· == '.'))).filter (!·.isEmpty)

/-- What the readings say of types, for one dialect. None where the dialect says no type for text or for a truth
value. -/
def Types.of (objs : List Verbalization.Obj) (facts : List Fact) (dialect : String) : Option Types := do
  let native := facts.foldl (fun (t : Std.HashMap String String) f => match f with
    | ("SQLDialectMapsSQLValueTypeToSQLType", [d, a, s]) => if d == dialect then t.insert a s else t
    | _ => t) {}
  let text ← native["TEXT"]?
  let truth ← native["BOOLEAN"]?
  let stated := facts.foldl (fun (t : Std.HashMap Words String) f => match f with
    | ("ObjectTypeHasConceptualDataType", [n, d]) => t.insert (n.splitOn " ") d
    | _ => t) {}
  return { parents := Join.subPairs objs
           dataType := objs.foldl (fun t o => match o with | .dataType n d => t.insert n d | _ => t) stated
           mode := objs.foldl (fun t o => match o with
             | .entityType n m => let w := modeWords m; if w.isEmpty then t else t.insert n [n ++ w, w]
             | _ => t) {}
           abstract := facts.foldl (fun t f => match f with
             | ("ConceptualDataTypeHasAbstractSQLType", [d, a]) => t.insert d a
             | _ => t) {}
           values := objs.foldl (fun t o => match o with | .values n vs => t.insert n vs | _ => t) {}
           takes := facts.filterMap fun f => match f with
             | ("SQLDialectTakesSQLFeature", [d, x]) => if d == dialect then some x else none
             | _ => none
           native, text, truth }

/-- A noun with the types above it, the nearest first. -/
def Types.line (T : Types) (n : Words) : List Words := n :: Join.ancestorsIn T.parents T.parents.length [n]

/-- The type a noun's values have in the dialect: that of its data type, its own or its nearest supertype's, else that
of the value type that identifies it or its nearest supertype with a reference mode. -/
def Types.at (T : Types) (n : Words) : String :=
  let said := fun (w : Words) => (T.line w).findSome? (T.dataType[·]?)
  let by_ := (said n).orElse fun _ => (T.line n).findSome? fun m => (T.mode[m]?.getD []).findSome? said
  (by_.bind fun d => T.abstract[d]?.bind (T.native[·]?)).getD T.text

/-- The values listed for a noun, its own or its nearest supertype's. -/
def Types.listed (T : Types) (n : Words) : List String := ((T.line n).findSome? (T.values[·]?)).getD []

/-- The names of the object types' tables. -/
def Map.objects (M : Map) : List String :=
  ((Sql.objEnts M.top M.group M.fts).map (·.1)).eraseDups

/-- A column that holds a noun's object: of an object type with a table, the key of that table. -/
def held (T : Types) (M : Map) (among : List String) (name : String) (n : Words) : Column :=
  let t := Sql.tabName (.object (M.top n))
  if among.contains t then { name, type := T.at (M.top n), refers := some t }
  else { name, type := T.at n, values := T.listed n }

/-- Whether a mandatory role is a column every row of its table fills: the table is that of the role's own object type
and not that of a supertype. -/
def Map.fills (M : Map) (r : String × Nat) : Bool :=
  match M.fts.find? (·.1 == r.1) with
  | some (k, ns) => M.group k ns == some r.2 && (ns[r.2]?.any fun n => M.top n == n)
  | none => false

/-- The column of a fact type grouped into an object type's table on role j. -/
def grouped (T : Types) (M : Map) (among : List String) (k : String) (ns : List Words) (j : Nat) : Column :=
  let filled := M.mandatory.contains (k, j) && M.fills (k, j)
  match ns with
  | [_, _] => { held T M among k (ns.getD (1 - j) []) with filled, unique := M.keys.contains (k, [1 - j]) }
  | _ => { name := k, type := T.truth, filled }

/-- The noun of an object type's table, by the table's name. -/
def Map.noun (M : Map) (t : String) : Words :=
  (M.fts.findSome? fun x => (M.group x.1 x.2).bind fun j => x.2[j]?.bind fun n =>
    if Sql.tabName (.object (M.top n)) == t then some (M.top n) else none).getD []

/-- The tables of the map with their columns, those of the object types first. -/
def tables (T : Types) (M : Map) : List Table :=
  let es := Sql.objEnts M.top M.group M.fts
  let among := M.objects ++ M.extra.map String.join
  let said := M.fts.foldl (fun (t : Std.HashMap String (List Words)) x => t.insert x.1 x.2) {}
  (((es.map (·.1)).eraseDups.map fun t =>
      { name := t, key := [t]
        columns := { name := t, type := T.at (M.noun t), filled := true, values := T.listed (M.noun t) } ::
          ((es.filter (·.1 == t)).map (·.2)).eraseDups.map fun k =>
            let ns := said.getD k []
            { grouped T M among k ns ((M.group k ns).getD 0) with name := k } }) ++
    (Sql.ownFts M.group M.fts).map fun x =>
      let cs := (List.range x.2.length).map (Sql.ownCol x.2)
      let key := ((ownKey M.keys x.1 x.2.length).getD (List.range x.2.length)).map fun i => cs.getD i ""
      { name := M.own x.1, key
        columns := (List.range x.2.length).map fun i =>
          { held T M among "" (x.2.getD i []) with name := Sql.ownCol x.2 i, filled := true }
        unique := (((M.keys.filter (·.1 == x.1)).map fun u =>
          u.2.map fun i => cs.getD i "").filter (· != key)).eraseDups }) ++
  M.extra.map fun n =>
    { name := String.join n, key := [String.join n]
      columns := [{ name := String.join n, type := T.at n, filled := true, values := T.listed n }] }

/-- The view leaves the map as it is: its tables, their columns and their keys are the core's own. -/
theorem tables_eq (T : Types) (M : Map) :
    (tables T M).map (fun t => (t.name, t.columns.map (·.name), t.key)) =
      Sql.tablesIn M.top M.own M.group M.keys M.fts ++ Bootstrap.referenceTables M.extra := by
  simp [tables, Sql.tablesIn, Bootstrap.referenceTables, Function.comp_def]

/-- Whether the tables hold a uniqueness constraint. A column of an object type's table has one value a row, so the
constraint over the table's own role is held. The one over the other role is a unique column, and a dialect says whether
such a column may be empty in several rows. In a fact type's own table it is the key or a unique list of columns. -/
def Map.holdsKey (M : Map) (T : Types) (u : String × List Nat) : Bool :=
  let takes := T.takes.contains
  match M.fts.find? (·.1 == u.1) with
  | some (k, ns) => match M.group k ns with
    | some j => u.2 == [j] || (takes "unique" &&
        ((M.mandatory.contains (k, j) && M.fills (k, j)) || takes "unique with nulls"))
    | none => ownKey M.keys k ns.length == some u.2 || takes "unique"
  | none => false

/-- Whether the tables hold what a constraint's sentence says: it gives uniqueness constraints that a table holds, and
mandatory roles, each a column that every row fills, and nothing else. A list of values is held where the dialect takes
a check. -/
def Map.holds (M : Map) (T : Types) (o : Verbalization.Obj) (c : CSchema) : Bool :=
  match o with
  | .values .. => T.takes.contains "check"
  | _ => c.rules.isEmpty && c.aggs.isEmpty && c.xucs.isEmpty && c.subs.isEmpty && c.tests.isEmpty &&
    c.ucs.all (M.holdsKey T) && c.mcs.all fun m => M.fills m.2

/-! ### As statements -/

private def names (cs : List String) : String := Sql.commas (cs.map Sql.quote)

private def literal (v : String) : String := "'" ++ v.replace "'" "''" ++ "'"

/-- A column as a table's definition says it. A reference to a table not yet made is said here only in a dialect that
takes one. -/
private def columnText (takes : String → Bool) (made : List String) (t : String) (c : Column) : String :=
  let refers := (c.refers.filter fun r => takes "foreign key" &&
    (r == t || made.contains r || takes "forward reference")).elim "" fun r =>
      s!" REFERENCES {Sql.quote r} ({Sql.quote r})"
  let among := if c.values.isEmpty || !takes "check" then "" else
    s!" CHECK ({Sql.quote c.name} IN ({Sql.commas (c.values.map literal)}))"
  let unique := c.unique && takes "unique" && (c.filled || takes "unique with nulls")
  s!"  {Sql.quote c.name} {c.type}" ++ (if c.filled then " NOT NULL" else "") ++
    (if unique then " UNIQUE" else "") ++ among ++ refers

/-- The statements that create the tables in their order, and after them the references a table could not yet make. -/
def statements (T : Types) (ts : List Table) : List String :=
  let takes := T.takes.contains
  let (made, _) := ts.foldl (fun (acc : List String × List String) t =>
    let lines := t.columns.map (columnText takes acc.2 t.name) ++ [s!"  PRIMARY KEY ({names t.key})"] ++
      (if takes "unique" then t.unique.map (fun u => s!"  UNIQUE ({names u})") else [])
    let made := s!"CREATE TABLE {Sql.quote t.name} (\n" ++ ",\n".intercalate lines ++ "\n)"
    (made :: acc.1, t.name :: acc.2)) ([], [])
  let owed := if !takes "foreign key" || takes "forward reference" then [] else ts.zipIdx.flatMap fun (t, i) =>
    let before := (ts.take (i + 1)).map (·.name)
    t.columns.filterMap fun c => (c.refers.filter (!before.contains ·)).map fun r =>
      s!"ALTER TABLE {Sql.quote t.name} ADD FOREIGN KEY ({Sql.quote c.name}) REFERENCES {Sql.quote r} ({Sql.quote r})"
  made.reverse ++ owed

private def remarks (head : String) (sentences : List String) : List String :=
  if sentences.isEmpty then [] else ("-- " ++ head) :: sentences.map fun s =>
    "--   " ++ " ".intercalate (((s.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty))

/-- The statements, and what the tables do not hold, each sentence as a comment in its own words: the constraints a
write has to be checked against, and the rules whose facts the tables take as they are given. -/
def text (T : Types) (M : Map) (claims : List (String × Verbalization.Obj × CSchema)) : List String :=
  let (rules, constraints) := claims.partition fun (_, _, c) => !c.rules.isEmpty || !c.aggs.isEmpty
  (statements T (tables T M)).map (· ++ ";") ++
    remarks "The tables do not hold these constraints. Each write has to be checked against them:"
      ((constraints.filter fun (_, o, c) => !M.holds T o c).map (·.1)) ++
    remarks "The facts these rules derive are not calculated by the tables:" (rules.map (·.1))

end Core.TableView
