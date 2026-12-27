import LambdaHost.Core.Storage
import Std.Data.HashSet
/-
THE APP'S STORE, AS SQLITE HOLDS IT. Core.Storage draws the map's tables, each with its columns; here are the
statements a store is asked in SQL over those tables, and what each leaves the store holding.

A table is named by its object type's noun, its words run together, or, where it is a fact type's own, by the fact
type. An object type's table is keyed by a column of the table's own name, holding the value at the role its facts are
grouped on, and has a column for each fact type grouped into it, named by the fact type, holding the value at the fact
type's other role, or T for a unary. A fact type's own table has a column for each role, named by the role's noun, with
the role's number after it where the noun plays more than one role, and is keyed by the roles of its first uniqueness,
or by all of them (ddlOf).

Each fact type has three statements (planOf), each taking a fact's values in role order as its parameters: one reading
its rows, one putting a fact and one dropping one. What a fact puts is a value in the cell of an object type's table at
the row its key names and its fact type's column, or a row of its fact type's own table (putOf), and a fact type's rows
are read back from what the store holds (readOf). Read back from the puts of a population, each fact type's rows are
the population's (read_store): the map loses no fact and invents none.
-/
namespace Core.Sql
open Verbalization (Words BReading)

/-! ### Names and statements -/

/-- A name as SQLite quotes an identifier: in double quotes, each double quote in it doubled. -/
def quote (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- A table's name: an object type's, its noun's words run together; a fact type's own, the fact type's name. -/
def tabName : Table → String
  | .object t => String.join t
  | .own k => k

/-- The column of role i of a fact type's own table, over the nouns of its reading: the role's noun, its words run
together, with the role's number after it where the noun plays more than one role. -/
def ownCol (ns : List Words) (i : Nat) : String :=
  let n := ns.getD i []
  if 1 < (ns.filter (· == n)).length then String.join n ++ toString (i + 1) else String.join n

/-- Parameter i of a statement, counted from 0, as SQLite numbers them from 1. -/
def param (i : Nat) : String := "?" ++ toString (i + 1)

/-- Names or values, separated by commas. -/
def commas (xs : List String) : String := ", ".intercalate xs

private def fives : List String → List (List String)
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: fives rest
  | [] => []
  | few => [few]

/-- Selects joined by one operator, UNION ALL or UNION, nested so that no compound select has more than five terms.
SQLite takes 500 to a compound by default and a Durable Object's database five. Each level adds at most a fourth of
the terms below it, so the statement grows by a constant factor, and the nesting is logarithmic in the terms. -/
def compound (op : String) (terms : List String) : String := go terms.length terms
where
  go : Nat → List String → String
    | 0, ts => op.intercalate ts
    | n + 1, ts =>
      if ts.length ≤ 5 then op.intercalate ts else
        go n ((fives ts).map fun
          | [t] => t
          | g => "SELECT * FROM (" ++ op.intercalate g ++ ")")

def unionAll (terms : List String) : String := compound " UNION ALL " terms

/-- What the store asks of a fact type, each statement taking a fact's values in role order as its parameters: the one
reading its rows, each in role order; the one putting a fact; and the one dropping one. -/
structure Plan where
  read : String
  put : String
  drop : String
deriving Repr, DecidableEq

/-- Quoted physical identifiers for reading one fact type. Columns are in
role order. For a grouped fact the key role (zero based) and the column
witnessing its presence are also used by the put and drop statements. -/
structure Projection where
  table : String
  columns : List String
  group : Option (Nat × String) := none

def projectionIn (top : Words → Words) (own : String → String) (g : Grouping) (k : String) (ns : List Words) :
    Option Projection :=
  match g k ns with
  | some j =>
    ns[j]?.map fun n =>
      let t := quote (tabName (.object (top n)))
      let c := quote k
      let cs := if ns.length = 1 then [t] else if j = 0 then [t, c] else [c, t]
      { table := t, columns := cs, group := some (j, c) }
  | none =>
    if ns.isEmpty then none else
      some { table := quote (own k), columns := (List.range ns.length).map fun i => quote (ownCol ns i) }

/-- Select expressions for the fact's rows, optionally binding one mapped
column to the first parameter. An empty grouped cell never states a fact. -/
def Projection.selectCols (p : Projection) (terms : List String) (fixed : Option String := none) : String :=
  let tests := (fixed.toList.map fun col => s!"{col} = ?1") ++
    (p.group.toList.map fun (_, col) => s!"{col} IS NOT NULL")
  s!"SELECT {commas terms} FROM {p.table}" ++
    if tests.isEmpty then "" else " WHERE " ++ " AND ".intercalate tests

/-- A fact type's statements, by its name and the nouns of its reading, under a grouping and the tops of the object
types. Grouped on a role j, its column of the table of the top of that role's noun: a unary's row is keyed by its
value, with T in the column, and a binary's by its value at role j, with its value at the other role in the column.
Grouped on none, a row of its own table, named by own. None for a fact type of no role. -/
def planIn (top : Words → Words) (own : String → String) (g : Grouping) (k : String) (ns : List Words) :
    Option Plan := do
  let p ← projectionIn top own g k ns
  let t := p.table
  let read := p.selectCols p.columns
  match p.group with
  | some (j, c) =>
    let up := s!" ON CONFLICT ({t}) DO UPDATE SET {c} = excluded.{c}"
    if ns.length = 1 then
      some
        { read := read
          put := s!"INSERT INTO {t} ({t}, {c}) VALUES (?1, 'T')" ++ up
          drop := s!"UPDATE {t} SET {c} = NULL WHERE {t} = ?1" }
    else
      some
        { read := read
          put := s!"INSERT INTO {t} ({t}, {c}) VALUES ({param j}, {param (1 - j)})" ++ up
          drop := s!"UPDATE {t} SET {c} = NULL WHERE {t} = {param j} AND {c} = {param (1 - j)}" }
  | none =>
    let values := p.columns.mapIdx fun i _ => param i
    let tests := p.columns.mapIdx fun i c => s!"{c} = {param i}"
    some
      { read := read
        put := s!"INSERT OR IGNORE INTO {t} ({commas p.columns}) VALUES ({commas values})"
        drop := s!"DELETE FROM {t} WHERE " ++ " AND ".intercalate tests }

/-- A fact type's statements under the map's tops (topOf). -/
def planOf (objs : List Verbalization.Obj) (g : Grouping) (k : String) (ns : List Words) : Option Plan :=
  planIn (topOf objs) id g k ns

/-- The statement creating an object type's table, by its name and the names of the fact types grouped into it. -/
def createObj (n : String) (ks : List String) : String :=
  s!"CREATE TABLE IF NOT EXISTS {quote n} ({quote n} TEXT NOT NULL PRIMARY KEY" ++
    String.join (ks.eraseDups.map fun k => s!", {quote k} TEXT") ++ ")"

/-- The statement creating a fact type's own table, by its name, the nouns of its reading and the roles of its key. -/
def createOwn (k : String) (ns : List Words) (ks : List Nat) : String :=
  let cs := (List.range ns.length).map fun i => quote (ownCol ns i)
  s!"CREATE TABLE IF NOT EXISTS {quote k} (" ++ commas (cs.map (· ++ " TEXT NOT NULL")) ++
    s!", PRIMARY KEY ({commas (ks.map fun i => cs.getD i "")}))"

/-- The name of the object type's table a fact type is grouped into, by its name and the nouns of its reading. -/
def objTab (top : Words → Words) (g : Grouping) (x : String × List Words) : Option String :=
  (g x.1 x.2).bind fun j => x.2[j]?.map fun n => tabName (.object (top n))

/-- The fact types grouped into object types' tables, each with its table's name. -/
def objEnts (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) : List (String × String) :=
  fts.filterMap fun x => (objTab top g x).map (·, x.1)

/-- The fact types with a table of their own: grouped on none, with a role. Each table is named by its fact type's
name, as own gives it a name of its own where that is an object type's table's. -/
def ownFts (g : Grouping) (fts : List (String × List Words)) : List (String × List Words) :=
  fts.filter fun x => (g x.1 x.2).isNone && !x.2.isEmpty

/-- The statements creating the map's tables, over the fact types, each with the nouns of its reading: each object
type's table once by its name, with a column for every fact type grouped into a table of that name, then each fact
type's own table, named by own and keyed by the roles of its first uniqueness among U, or by all of them. -/
def ddlIn (top : Words → Words) (own : String → String) (g : Grouping) (U : List (String × List Nat))
    (fts : List (String × List Words)) : List String :=
  let es := objEnts top g fts
  (es.map (·.1)).eraseDups.map (fun n => createObj n ((es.filter (·.1 == n)).map (·.2))) ++
    (ownFts g fts).map fun x => createOwn (own x.1) x.2 ((ownKey U x.1 x.2.length).getD (List.range x.2.length))

/-- The map's tables as ddlIn creates them, each with its name, its columns and its key's columns. -/
def tablesIn (top : Words → Words) (own : String → String) (g : Grouping) (U : List (String × List Nat))
    (fts : List (String × List Words)) : List (String × List String × List String) :=
  let es := objEnts top g fts
  (es.map (·.1)).eraseDups.map (fun n => (n, n :: ((es.filter (·.1 == n)).map (·.2)).eraseDups, [n])) ++
    (ownFts g fts).map fun x =>
      let cs := (List.range x.2.length).map (ownCol x.2)
      (own x.1, cs, ((ownKey U x.1 x.2.length).getD (List.range x.2.length)).map fun i => cs.getD i "")

/-- The statements creating the map's tables, over the fact types the readings declare. -/
def ddlOf (objs : List Verbalization.Obj) (g : Grouping) : List String :=
  ddlIn (topOf objs) id g (schemaOf objs).ucs (factTypesOf objs)

/-- Whether no name of the list is said twice, in one pass over the names seen. -/
def distinctB (xs : List String) : Bool :=
  (xs.foldl (fun (acc : Std.HashSet String × Bool) x =>
    if acc.1.contains x then (acc.1, false) else (acc.1.insert x, acc.2)) ({}, true)).2

/-- Whether the names keep the tables and columns apart, as the statements take them to be: each fact type is named
once, no two own tables have one name and none has the name of an object type's table, no fact type grouped into an
object type's table has the name of the table's key, and no own table has two columns of one name. -/
def apartIn (top : Words → Words) (own : String → String) (g : Grouping) (fts : List (String × List Words)) : Bool :=
  let es := objEnts top g fts
  let owns := ownFts g fts
  let ownNames := owns.map fun x => own x.1
  let entNames := (es.map (·.1)).foldl (·.insert ·) ({} : Std.HashSet String)
  distinctB (fts.map (·.1)) && distinctB ownNames && (ownNames.all fun n => !entNames.contains n) &&
    (es.all fun e => e.1 != e.2) && owns.all fun x => distinctB ((List.range x.2.length).map (ownCol x.2))

/-! ### The forms the store is asked through -/

/-- The plan table's rows, over the fact types each with the nouns of its reading: each fact type with its statements,
as ⟨name, read, put, drop⟩. -/
def planRowsIn (top : Words → Words) (own : String → String) (g : Grouping) (fts : List (String × List Words)) :
    List Obj :=
  fts.filterMap fun x => (planIn top own g x.1 x.2).map fun p => .q [.a x.1, .a p.read, .a p.put, .a p.drop]

/-- Each fact type and one-based role position with its read statement, the player bound to ?1. Results retain the
whole fact in role order. -/
def roleRows (top : Words → Words) (own : String → String) (g : Grouping) (fts : List (String × List Words)) :
    List Obj :=
  fts.flatMap fun (k, ns) =>
    match projectionIn top own g k ns with
    | none => []
    | some p => p.columns.mapIdx fun i col =>
      Obj.q [.q [.a k, .n (i + 1)], .a (p.selectCols p.columns (some col))]

/-- Rows found by their first. -/
def keyed (rows : List Obj) : Obj := (keyedP (.q [.n 1, .q rows])).getD (.q [])

def roleReads (top : Words → Words) (own : String → String) (g : Grouping) (fts : List (String × List Words)) : Obj :=
  keyed (roleRows top own g fts)

/-! Each statement is a definition of its own, named for what it does and for its fact type or role. So one is found at
the same cost, however many there are. -/

/-- A definition's name: what it is for, then of what, over what says the parts. -/
def nameF (p : String) (parts : List Form) : Form :=
  .comp (.prim "implode") (.pair (.const (.a "")) (listF (.const (.a p) :: parts)))

/-- The statement so named. -/
def statementF (p : String) (parts : List Form) : Form := .comp (.prim "apply") (.pair (nameF p parts) (.const (.q [])))

/-- What reads a role, for one value and for several. -/
def oneAt : String := "one "
def manyAt : String := "many "
def roleName (p k : String) (n : Nat) : String := "".intercalate [p, k, " ", toString n]

/-- The definitions of rows that each hold a role's statement, and of those that hold a fact type's three. -/
def roleDefs (p : String) (rows : List Obj) : List (String × Form) := rows.filterMap fun
  | .q [.q [.a k, .n n], .a sql] => some (roleName p k n, .const (.a sql))
  | _ => none
def planDefs (rows : List Obj) : List (String × Form) := rows.flatMap fun
  | .q [.a k, .a read, .a put, .a drop] =>
    [("read " ++ k, .const (.a read)), ("put " ++ k, .const (.a put)), ("drop " ++ k, .const (.a drop))]
  | _ => []

/-- Texts in JSON as the text of their list. -/
def arrayTextF (xs : Form) : Form :=
  let join := fun sep ys => Form.comp (.prim "implode") (.pair (.const (.a sep)) ys)
  join "" (listF [.const (.a "["), join "," xs, .const (.a "]")])

/-- Values as one text, a list in JSON, which a statement binds as one parameter. -/
def listTextF (xs : Form) : Form := arrayTextF (.comp (.alpha (.prim "quote_str")) xs)

/-- A fact type's name to its plan row, by the plan table keyed (theta:keyed): the first row of that name. -/
def planF (ix : Obj) : Form := .comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const ix)))

/-- Fact types' names to each with its read statement, as ⟨name, statement⟩. -/
def readSqlF (ix : Obj) : Form := .alpha (.pair (.prim "id") (.comp (.sel 2) (planF ix)))

/-- A fact to its step of a program, by what the statement of its fact type is for: ⟨put, the statement, the fact's
values⟩, a put step binding each value as its text. -/
def stepF (p : String) : Form := listF [.const (.a "put"), statementF p [.sel 1], .prim "tl"]

/-- Over a list of facts: the list keyed by fact type (theta:keyed), an entry ⟨fact type, fact⟩ for each. -/
def keyedFactsF : Form :=
  .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.alpha (.pair (.sel 1) (.prim "id"))))

/-- Over a list of facts: each fact type among them once (dedup), beside the list keyed by fact type (keyedFactsF), so
what a fact type's facts share is found once for all of them. -/
def byTypeF : Form := .comp (.prim "distr") (.pair (.comp (.prim "dedup") (.alpha (.sel 1))) keyedFactsF)

/-- Over ⟨fact type, the facts keyed by fact type⟩: that type's facts, found by key (theta:at_key), in their order. -/
def typeFactsF : Form := .comp (.alpha (.sel 2)) (.prim "theta:at_key")

/-- Facts to the steps putting each, and to those dropping each. -/
def putStepsF : Form := .alpha (stepF "put ")
def dropStepsF : Form := .alpha (stepF "drop ")

/-! ### What was entered since the store was built

The facts entered since a store was built are kept in a table beside the map's, each as its text in JSON. A change
writes them there in the program that makes it (Serve.commitF), and the next compile reads them there and carries them
(Serve.factsVerbF). So what it carries costs what was entered, whatever else the store holds. -/

/-- The table's name, which has a dot, as no fact type's and no object type's has. -/
def since : String := "entered.since"

def sinceDDL : String := s!"CREATE TABLE IF NOT EXISTS {quote since} (fact TEXT NOT NULL PRIMARY KEY) WITHOUT ROWID"

/-- Its statements. It is read as rows of a fact and one of its values, in role order, and several facts are put in or
dropped at once, as a list in JSON. -/
def sincePlan : Plan where
  read := s!"SELECT f.fact, v.value FROM {quote since} f, json_each(f.fact) v ORDER BY f.fact, v.key"
  put := s!"INSERT OR IGNORE INTO {quote since} SELECT value FROM json_each(?1)"
  drop := s!"DELETE FROM {quote since} WHERE fact IN (SELECT value FROM json_each(?1))"

def sinceRow : Obj := .q [.a since, .a sincePlan.read, .a sincePlan.put, .a sincePlan.drop]

/-- Facts to what says them all to that table's statements, a fact of it as the other steps are made from, or to none. -/
def sinceF : Form :=
  .cond (.prim "null") (.const (.q []))
    (listF [.pair (.const (.a since)) (arrayTextF (.alpha (listTextF (.prim "id"))))])

/-- A database to the facts that table holds. -/
def sinceFactsF : Form :=
  let rows := Form.comp (.prim "sqlite:query") (listF [.prim "id", .const (.a sincePlan.read), .const (.q [])])
  .comp (.alpha (.comp (.alpha (.sel 2)) (.prim "theta:at_key")))
    (.comp (.comp (.prim "distr") (.pair (.comp (.prim "dedup") (.alpha (.sel 1)))
      (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))))) rows)

/-- The roles a fact type's own table is keyed by: its first uniqueness's, or all of them. -/
def keyOf (objs : List Verbalization.Obj) (k : String) (n : Nat) : List Nat :=
  (ownKey (schemaOf objs).ucs k n).getD (List.range n)

/-! ### The served calls

The store is asked through two registered functions, which the host gives a body: sqlite:query, ⟨database, statement,
parameters⟩ to the rows the statement answers, and sqlite:program, ⟨database, steps⟩ to what each step answers, the
steps run in one transaction. The forms below apply them by name; what they answer is the host's, and the statements
they ask are this module's. -/

/-- ⟨database, fact type names⟩ to the table the database holds of them: each name with the rows its read statement
answers, and a name with no statement, as a value constraint's values the judge holds itself, with none. -/
def loadF (ix : Obj) : Form :=
  .comp (.alpha (.cond (.comp (.prim "theta:has_key") (.pair (.sel 2) (.const ix)))
    (.pair (.sel 2) (.comp (.prim "sqlite:query")
      (listF [.sel 1, .comp (.sel 2) (.comp (planF ix) (.sel 2)), .const (.q [])])))
    (.pair (.sel 2) (.const (.q []))))) (.prim "distl")

/-- ⟨database, fact type name⟩ to the rows the database holds of that fact type. -/
def readF (ix : Obj) : Form :=
  .comp (.prim "sqlite:query") (listF [.sel 1, .comp (.sel 2) (.comp (planF ix) (.sel 2)), .const (.q [])])

/-- ⟨database, population⟩ to what the database answers to the program creating the map's tables (the statements
ddl) and putting the population's facts. -/
def initF (ddl : List String) : Form :=
  .comp (.prim "sqlite:program") (.pair (.sel 1) (.comp (.prim "concat")
    (.pair (.const (.q (ddl.map fun d => .q [.a "exec", .a d]))) (.comp (.prim "app:put_steps") (.sel 2)))))

/-! ### What the store holds -/

/-- What a fact puts in the store: a value in the cell of a table's row, by its key, and column; or a row of a table,
with the roles its key is of. -/
inductive Put where
  | cell (t key col val : String)
  | row (t : String) (ks : List Nat) (vals : List String)
deriving DecidableEq, Repr

/-- The fact type a put is of: the column of a cell, the table of a row. -/
def Put.ft : Put → String
  | .cell _ _ c _ => c
  | .row t _ _ => t

/-- What a fact puts in the store under a grouping. Grouped on a role, in the table of the top of that role's noun,
its value at the role as the row's key and, in its fact type's column, T for a unary or its value at the other role;
grouped on none, its values as a row of its fact type's own table. None where its fact type is not declared or it has
not as many values as the reading has nouns. -/
def putOf (objs : List Verbalization.Obj) (g : Grouping) (f : Fact) : Option Put :=
  match readingOf objs f.1 with
  | none => none
  | some r =>
    if f.2.length = (Join.nounsOf r).length then
      match g f.1 (Join.nounsOf r) with
      | some j =>
        match (Join.nounsOf r)[j]?, f.2[j]? with
        | some n, some e =>
          some (.cell (tabName (.object (topOf objs n))) e f.1 (if f.2.length = 1 then "T" else f.2.getD (1 - j) ""))
        | _, _ => none
      | none => some (.row f.1 (keyOf objs f.1 f.2.length) f.2)
    else none

/-- What the store holds of a population: each fact's put. -/
def storeOf (objs : List Verbalization.Obj) (g : Grouping) (M : List Fact) : List Put := M.filterMap (putOf objs g)

/-- The row a put holds of the fact type it is of, in role order. Grouped on a role, a value in the fact type's
column of its table: a unary's row is the key, a binary's the key at the role it is grouped on and the value at the
other. Grouped on none, a row of its own table. -/
def rowAt (objs : List Verbalization.Obj) (g : Grouping) (k : String) (p : Put) : Option (List String) :=
  match readingOf objs k with
  | none => none
  | some r =>
    match g k (Join.nounsOf r), p with
    | some j, .cell t e _ v =>
      match (Join.nounsOf r)[j]? with
      | none => none
      | some n =>
        if t = tabName (.object (topOf objs n)) then
          some (if (Join.nounsOf r).length = 1 then [e] else if j = 0 then [e, v] else [v, e])
        else none
    | none, .row _ _ vs => some vs
    | _, _ => none

/-- The row of fact type k a put holds, where it is of k. -/
def rowOf (objs : List Verbalization.Obj) (g : Grouping) (k : String) (p : Put) : Option (List String) :=
  if p.ft = k then rowAt objs g k p else none

/-- A fact type's rows read back from what the store holds, as its read statement answers them. -/
def readOf (objs : List Verbalization.Obj) (g : Grouping) (k : String) (st : List Put) : List (List String) :=
  st.filterMap (rowOf objs g k)

/-- A row of one or two values, rebuilt from its value at role j and the cell's. -/
theorem rebuild {xs : List String} {j : Nat} {e : String} (hl : xs.length ≤ 2) (hj : xs[j]? = some e) :
    (if xs.length = 1 then [e] else if j = 0 then [e, if xs.length = 1 then "T" else xs.getD (1 - j) ""]
      else [if xs.length = 1 then "T" else xs.getD (1 - j) "", e]) = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hj
  · rcases j with _ | j <;> simp_all
  · rcases j with _ | _ | j <;> simp_all
  · simp at hl

/-- A put holds a row of the fact type it is of only. -/
theorem rowOf_ft {objs : List Verbalization.Obj} {g : Grouping} {k : String} {p : Put} {row : List String}
    (h : rowOf objs g k p = some row) : p.ft = k := by
  unfold rowOf at h
  by_cases hk : p.ft = k
  · exact hk
  · simp [hk] at h

/-- A fact's put is of its fact type, and holds the fact's row, where the grouping groups only unaries and
binaries. -/
theorem put_row {objs : List Verbalization.Obj} {g : Grouping} (hg : ∀ k ns j, g k ns = some j → ns.length ≤ 2)
    {f : Fact} {p : Put} (h : putOf objs g f = some p) : p.ft = f.1 ∧ rowOf objs g f.1 p = some f.2 := by
  unfold putOf at h
  cases hr : readingOf objs f.1 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hl : f.2.length = (Join.nounsOf r).length
    · rw [ite_cond_eq_true _ _ (eq_true hl)] at h
      cases hgj : g f.1 (Join.nounsOf r) with
      | none =>
        simp only [hgj, Option.some.injEq] at h
        subst h
        simp [Put.ft, rowOf, rowAt, hr, hgj]
      | some j =>
        simp only [hgj] at h
        cases hn : (Join.nounsOf r)[j]? with
        | none => simp [hn] at h
        | some n =>
          cases he : f.2[j]? with
          | none => simp [hn, he] at h
          | some e =>
            simp only [hn, he, Option.some.injEq] at h
            subst h
            refine ⟨rfl, ?_⟩
            simp only [rowOf, rowAt, Put.ft, hr, hgj, hn, ↓reduceIte, Option.some.injEq]
            rw [← hl]
            exact rebuild (hl ▸ hg _ _ _ hgj) he
    · rw [ite_cond_eq_false _ _ (eq_false hl)] at h
      simp at h

/-- Read back from the puts of a population, each fact type's rows are the population's, where every fact has a put
and the grouping groups only unaries and binaries: a row is read back exactly where the population holds it. -/
theorem read_store {objs : List Verbalization.Obj} {g : Grouping} (hg : ∀ k ns j, g k ns = some j → ns.length ≤ 2)
    {M : List Fact} (hM : ∀ f ∈ M, (putOf objs g f).isSome) (k : String) (row : List String) :
    row ∈ readOf objs g k (storeOf objs g M) ↔ (k, row) ∈ M := by
  simp only [readOf, storeOf, List.mem_filterMap]
  constructor
  · rintro ⟨p, ⟨f, hf, hfp⟩, hpr⟩
    obtain ⟨hft, hrow⟩ := put_row hg hfp
    have hk : f.1 = k := hft.symm.trans (rowOf_ft hpr)
    subst hk
    rw [hrow] at hpr
    cases Option.some.inj hpr
    exact hf
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hM _ h)
    exact ⟨p, ⟨_, h, hp⟩, (put_row hg hp).2⟩

/-! ### What the statements do -/

/-- Whether two puts claim one place: the cell of one table, key and column; or rows of one table with the same values
at the roles of its key. -/
def clash : Put → Put → Bool
  | .cell t e c _, .cell t' e' c' _ => t == t' && e == e' && c == c'
  | .row t ks vs, .row t' _ vs' => t == t' && ks.map (vs[·]?) == ks.map (vs'[·]?)
  | _, _ => false

/-- What putting p does, as SQLite runs its put statement: a value takes its cell from any value the cell held, and a
row is ignored where its table holds a row with the same values at its key. -/
def apply (st : List Put) (p : Put) : List Put :=
  match p with
  | .cell .. => st.filter (fun q => !clash p q) ++ [p]
  | .row .. => if st.any (clash p) then st else st ++ [p]

/-- What dropping p does, as SQLite runs its drop statement: the cell's value, where it is p's, is cleared, and a row
with all of p's values is deleted. -/
def dropP (st : List Put) (p : Put) : List Put := st.filter (· != p)

/-- Puts no two of which claim one place unless they are one. -/
def Apart (st : List Put) : Prop := ∀ p ∈ st, ∀ q ∈ st, clash p q = true → p = q

theorem apart_sub {st st' : List Put} (h : Apart st) (hs : ∀ x ∈ st', x ∈ st) : Apart st' :=
  fun p hp q hq hc => h p (hs p hp) q (hs q hq) hc

/-- Putting p, apart from what the store holds, leaves the store holding what it held and p. -/
theorem apply_mem {st : List Put} {p : Put} (h : ∀ q ∈ st, clash p q = true → q = p) (x : Put) :
    x ∈ apply st p ↔ x ∈ st ∨ x = p := by
  cases p with
  | cell t e c v =>
    simp only [apply, List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true']
    constructor
    · rintro (⟨hx, -⟩ | rfl)
      · exact Or.inl hx
      · exact Or.inr rfl
    · rintro (hx | rfl)
      · cases hcx : clash (.cell t e c v) x
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr (h x hx hcx)
      · exact Or.inr rfl
  | row t ks vs =>
    by_cases ha : st.any (clash (.row t ks vs)) = true
    · simp only [apply, ha, ↓reduceIte]
      obtain ⟨q, hq, hcq⟩ := List.any_eq_true.mp ha
      have := h q hq hcq
      subst this
      constructor
      · exact Or.inl
      · rintro (hx | rfl)
        · exact hx
        · exact hq
    · simp [apply, ha]

/-- Putting each of ps in turn, over a store whose puts and ps are apart, leaves the store holding what it held and
ps. -/
theorem apply_all : ∀ (ps st : List Put), Apart (st ++ ps) → ∀ x, x ∈ ps.foldl apply st ↔ x ∈ st ∨ x ∈ ps
  | [], st, _, x => by simp
  | p :: ps, st, h, x => by
    have hp : ∀ q ∈ st, clash p q = true → q = p := fun q hq hc =>
      (h p (by simp) q (List.mem_append_left _ hq) hc).symm
    have hm := apply_mem hp
    have ih := apply_all ps (apply st p) (apart_sub h fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · rcases (hm y).mp hy with hy | rfl
        · exact List.mem_append_left _ hy
        · simp
      · simp [hy]) x
    rw [List.foldl_cons, ih, hm]
    simp only [List.mem_cons]
    exact or_assoc

/-- Dropping each of ps in turn leaves the store holding what it held but ps. -/
theorem drop_all : ∀ (ps st : List Put) (x : Put), x ∈ ps.foldl dropP st ↔ x ∈ st ∧ x ∉ ps
  | [], st, x => by simp
  | p :: ps, st, x => by
    rw [List.foldl_cons, drop_all ps (dropP st p) x]
    simp only [dropP, List.mem_filter, bne_iff_ne, ne_eq, List.mem_cons, not_or]
    exact and_assoc

/-- A fact's put, of an object type's table: the fact's reading and grouping role, and its value there as the key. -/
theorem put_cell {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {t e c v : String}
    (h : putOf objs g f = some (.cell t e c v)) :
    ∃ r j, readingOf objs f.1 = some r ∧ g f.1 (Join.nounsOf r) = some j ∧ f.2.length = (Join.nounsOf r).length ∧
      f.2[j]? = some e ∧ c = f.1 := by
  unfold putOf at h
  cases hr : readingOf objs f.1 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hl : f.2.length = (Join.nounsOf r).length
    · rw [ite_cond_eq_true _ _ (eq_true hl)] at h
      cases hgj : g f.1 (Join.nounsOf r) with
      | none => simp [hgj] at h
      | some j =>
        simp only [hgj] at h
        cases hn : (Join.nounsOf r)[j]? with
        | none => simp [hn] at h
        | some n =>
          cases he : f.2[j]? with
          | none => simp [hn, he] at h
          | some e' =>
            simp only [hn, he, Option.some.injEq, Put.cell.injEq] at h
            exact ⟨r, j, rfl, hgj, hl, by rw [he, h.2.1], h.2.2.1.symm⟩
    · rw [ite_cond_eq_false _ _ (eq_false hl)] at h
      simp at h

/-- A fact's put, of its fact type's own table: the fact's reading, its key's roles and its values. -/
theorem put_own {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {t : String} {ks : List Nat}
    {vs : List String} (h : putOf objs g f = some (.row t ks vs)) :
    ∃ r, readingOf objs f.1 = some r ∧ f.2.length = (Join.nounsOf r).length ∧ t = f.1 ∧
      ks = keyOf objs f.1 f.2.length ∧ vs = f.2 := by
  unfold putOf at h
  cases hr : readingOf objs f.1 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hl : f.2.length = (Join.nounsOf r).length
    · rw [ite_cond_eq_true _ _ (eq_true hl)] at h
      cases hgj : g f.1 (Join.nounsOf r) with
      | none =>
        simp only [hgj, Option.some.injEq, Put.row.injEq] at h
        exact ⟨r, rfl, hl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
      | some j =>
        simp only [hgj] at h
        cases hn : (Join.nounsOf r)[j]? <;> cases he : f.2[j]? <;> simp [hn, he] at h
    · rw [ite_cond_eq_false _ _ (eq_false hl)] at h
      simp at h

/-! ### The store of a population -/

/-- Two facts with one put are one, where the grouping groups only unaries and binaries. -/
theorem putOf_inj {objs : List Verbalization.Obj} {g : Grouping} (hg : ∀ k ns j, g k ns = some j → ns.length ≤ 2)
    {f f' : Fact} {p : Put} (h : putOf objs g f = some p) (h' : putOf objs g f' = some p) : f = f' := by
  obtain ⟨h1, h2⟩ := put_row hg h
  obtain ⟨h1', h2'⟩ := put_row hg h'
  have hk : f.1 = f'.1 := h1.symm.trans h1'
  rw [hk, h2'] at h2
  exact Prod.ext hk (Option.some.inj h2).symm

/-- Putting each fact a write adds over the store of a population leaves the store of the population and those facts,
where their puts are apart. -/
theorem put_store {objs : List Verbalization.Obj} {g : Grouping} (M A : List Fact)
    (h : Apart (storeOf objs g (M ++ A))) (x : Put) :
    x ∈ (storeOf objs g A).foldl apply (storeOf objs g M) ↔ x ∈ storeOf objs g (M ++ A) := by
  have he : storeOf objs g (M ++ A) = storeOf objs g M ++ storeOf objs g A := List.filterMap_append
  rw [he] at h ⊢
  rw [apply_all _ _ h x, List.mem_append]

/-- Dropping the puts of facts R from the store of a population leaves the store of its other facts, where the
grouping groups only unaries and binaries. -/
theorem drop_store {objs : List Verbalization.Obj} {g : Grouping} (hg : ∀ k ns j, g k ns = some j → ns.length ≤ 2)
    (M R : List Fact) (x : Put) :
    x ∈ (storeOf objs g R).foldl dropP (storeOf objs g M) ↔
      x ∈ storeOf objs g (M.filter fun f => !decide (f ∈ R)) := by
  rw [drop_all]
  simp only [storeOf, List.mem_filterMap, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨f, hf, hfx⟩, hn⟩
    exact ⟨f, ⟨hf, fun hr => hn ⟨f, hr, hfx⟩⟩, hfx⟩
  · rintro ⟨f, ⟨hf, hr⟩, hfx⟩
    refine ⟨⟨f, hf, hfx⟩, ?_⟩
    rintro ⟨f', hf', hfx'⟩
    exact hr (by rw [putOf_inj hg hfx hfx']; exact hf')

/-- Two rows of one length that agree at every position are one. -/
theorem eq_of_agree {x y : List String} (hl : x.length = y.length) (h : ∀ i < x.length, x[i]? = y[i]?) : x = y := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < x.length
  · exact h i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The puts of a population that validates are apart, under a grouping that keeps the rules: two in one cell are of
facts of one fact type agreeing at the role a uniqueness spans, or at a unary's one role, and two rows with one key's
values are of facts agreeing at a uniqueness's roles, or at every role. -/
theorem apart_of_valid {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {M : List Fact}
    (hv : validSpec (schemaOf objs) M = true) : Apart (storeOf objs g M) := by
  intro p hp q hq hc
  obtain ⟨f, hf, hfp⟩ := List.mem_filterMap.mp hp
  obtain ⟨f', hf', hfq⟩ := List.mem_filterMap.mp hq
  have hx : f.2 ∈ ofType M f.1 := List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp⟩, rfl⟩
  suffices hff : f = f' by
    subst hff
    rw [hfp] at hfq
    exact Option.some.inj hfq
  cases p with
  | cell t e c v =>
    cases q with
    | row => simp [clash] at hc
    | cell t' e' c' v' =>
      simp only [clash, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      obtain ⟨r, j, hr, hgj, hl, he, hc⟩ := put_cell hfp
      obtain ⟨r', j', hr', hgj', hl', he', hc'⟩ := put_cell hfq
      have hk : f.1 = f'.1 := hc.symm.trans hc'
      rw [← hk, hr] at hr'
      cases Option.some.inj hr'
      rw [← hk, hgj] at hgj'
      cases Option.some.inj hgj'
      have hy : f'.2 ∈ ofType M f.1 := List.mem_map.mpr ⟨f', List.mem_filter.mpr ⟨hf', by simp [hk]⟩, rfl⟩
      have hfun := hg.onFunctional _ _ _ hgj
      simp only [functional, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hfun
      obtain ⟨hj, h1 | hu⟩ := hfun
      · refine Prod.ext hk (eq_of_agree (by rw [hl, hl']) fun i hi => ?_)
        have : i = j := by omega
        subst this
        rw [he, he']
      · have hu' := uc_of_valid_ks (u := (f.1, [j])) hv (by simpa using hu)
        refine Prod.ext hk (uc_unique_ks hu' hx hy fun i hi => ?_)
        simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨by rw [he]; rfl, by rw [he, he']⟩
  | row t ks vs =>
    cases q with
    | cell => simp [clash] at hc
    | row t' ks' vs' =>
      simp only [clash, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hks⟩ := hc
      obtain ⟨r, hr, hl, ht, hk0, hv0⟩ := put_own hfp
      obtain ⟨r', hr', hl', ht', -, hv0'⟩ := put_own hfq
      have hk : f.1 = f'.1 := ht.symm.trans ht'
      rw [← hk, hr] at hr'
      cases Option.some.inj hr'
      have hy : f'.2 ∈ ofType M f.1 := List.mem_map.mpr ⟨f', List.mem_filter.mpr ⟨hf', by simp [hk]⟩, rfl⟩
      subst hk0 hv0 hv0'
      unfold keyOf at hks
      cases hok : ownKey (schemaOf objs).ucs f.1 f.2.length with
      | some ks0 =>
        simp only [hok, Option.getD_some] at hks
        obtain ⟨hu, hlt⟩ := ownKey_spec hok
        refine Prod.ext hk (uc_unique_ks (uc_of_valid_ks hv hu) hx hy fun i hi => ⟨?_, ?_⟩)
        · simp [List.getElem?_eq_getElem (hlt i hi)]
        · exact List.map_inj_left.mp hks i hi
      | none =>
        simp only [hok, Option.getD_none] at hks
        refine Prod.ext hk (eq_of_agree (by rw [hl, hl']) fun i hi => ?_)
        exact List.map_inj_left.mp hks i (List.mem_range.mpr hi)

/-- Halpin's default groups only unaries and binaries. -/
theorem halpin_le_two (objs : List Verbalization.Obj) (k : String) (ns : List Words) (j : Nat)
    (h : halpinGrouping objs k ns = some j) : ns.length ≤ 2 := by
  rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [halpinGrouping, halpinIn] at h
  · simp
  · simp
  · simp [halpinGrouping, halpinIn] at h

end Core.Sql
