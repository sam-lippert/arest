import LambdaHost.Core.Commands
import LambdaHost.Core.FieldDesign

/-! The resource is the only source of editable roles. Table and column
names, the direction of a functional fact and membership in the application
all come from the compiler. The host never accepts a SQL or fact recipe. -/
namespace Core.Serve.Crud

private def text (s : String) := Form.const (.a s)
private def num (n : Nat) := Form.const (.n n)
private def empty := Form.const (.q [])
private def atF (n : Nat) (f : Form) := Form.comp (.sel n) f
private def val (n : Nat) (f : Form) := atF 2 (atF n f)
private def unary (op : String) (x : Form) := Form.comp (.prim op) x
private def bin (op : String) (x y : Form) := unary op (.pair x y)
private def eqF := bin "eq"
private def has := bin "member"
private def cat := bin "cat"
private def prop (s : String) (x : Form) := Form.pair (text s) x
private def nullF := unary "null"
private def neg := unary "not"
private def both := bin "and"
private def either (x y : Form) := neg (both (neg x) (neg y))
private def keep (pred rows : Form) := Form.comp (.filter pred) rows
private def project (f rows : Form) := Form.comp (.alpha f) rows
private def flatten (rows : List Form) := unary "concat" (listF rows)
private def prepend := bin "apndl"
private def tail := unary "tl"
private def zip := bin "theta:zip"
private def lookup (key ix : Form) := bin "theta:at_key" key ix

/-- Only the key of this grouped row may be withdrawn. Do not cascade to
an unrelated application fact, a machine event or a hidden stored field.
An indexed existence probe suffices even for a frequently used reference. -/
private def blockers (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (table : String) (editable : List String) : String :=
  let checks := A.pl.roles.filterMap fun (t,k,i) => do
    guard (t == table && A.P.any (·.1 == k))
    let ns ← fts.lookup k
    let p ← Sql.projectionIn m.top m.own m.group k ns
    guard (!(editable.contains k && p.group.any (·.1 + 1 == i)))
    let col ← p.columns[i-1]?
    return "EXISTS (" ++ p.selectCols ["1"] (some col) ++ ")"
  if checks.isEmpty then "" else "SELECT 1 WHERE " ++ " OR ".intercalate checks

/-- Static eligibility for an ordinary input. The publication and the
edit planner share this check. A derived consequence or a machine event
can appear on a screen without being an editable predicate. A fact type
derived in part (marked +) also holds what is entered, so it is one, but
for what is owed, which the write that calls for it enters. -/
def eligibleIn (withheld : Std.HashSet String) (A : App) (k : String) : Bool :=
  !withheld.contains k && (A.fts.lookup k).any fun ns => A.P.contains (k, ns.length) && !ns.any A.sealed.contains

/-- The fact types no ordinary input enters: what rules alone derive, what triggers a machine, what the machines hold and
what the policy reads. A caller holds them and asks eligibleIn, so that they are worked out once. -/
def withheld (A : App) : Std.HashSet String :=
  let entered := Std.HashSet.ofList (A.enters.map (·.ft))
  .ofList ((ruleHeads A.S.lv).filter (!entered.contains ·) ++ (triggers A).map Prod.fst ++
    [A.ik, A.cur, A.passed, owed, NavPolicy.auth, NavPolicy.grants, NavPolicy.publicGrant] ++ NavPolicy.gated A.fts)

/-- The fact types with a table of their own that a person enters facts of. -/
def taken (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) (declared : List String) : List String :=
  let names := withheld A
  let allowed := eligibleIn names A
  let said := Std.HashSet.ofList declared
  ((Sql.ownFts m.group fts).map Prod.fst).filter fun k => said.contains k && allowed k

/-- Each collection whose ids the store gives, by each name it has, with the statement of the next one: an entity type
whose reference value has the data type autoCounter, as the value type that identifies it says or its own declaration,
and each subtype of it. The ids are those of its table and those in each role that it, or a type of the same table,
plays. typed holds the data types that are declared. -/
def counting (b : Bootstrap.Model) (m : Bootstrap.Mapping) (A : App) (typed : List Fact) : List (String × String) :=
  let auto := (ofType typed "ObjectTypeHasConceptualDataType").filterMap fun
    | [n, "autoCounter"] => some n
    | _ => none
  if auto.isEmpty then [] else
  let own := (ofType b.controls Bootstrap.refMode).filterMap fun
    | [e, v] => if auto.contains e || auto.contains v then some (e.splitOn " ") else none
    | _ => none
  let types := (ofType b.controls Bootstrap.objectKind).filterMap fun v => v.head?.map (·.splitOn " ")
  let counted := types.filter fun n => (n :: Join.ancestorsIn b.links b.links.length [n]).any own.contains
  let table := fun (n : Verbalization.Words) => String.join (m.top n)
  let statement := fun (t : String) =>
    let held := if m.tables.any fun (x, _, ks) => x == t && ks == [t] then
      ["SELECT " ++ Sql.quote t ++ " AS n FROM " ++ Sql.quote t] else []
    nextSql (held ++ A.pl.roles.filterMap fun (x, k, i) => do
      guard (x == t)
      let p ← Sql.projectionIn m.top m.own m.group k (← b.fts.lookup k)
      let col ← p.columns[i-1]?
      guard (p.table != Sql.quote t || col != Sql.quote t)
      return p.selectCols [col ++ " AS n"])
  let next := (counted.map table).eraseDups.map fun t => (t, statement t)
  counted.flatMap fun n => match next.lookup (table n) with
    | some sql => [String.join n, " ".intercalate n].eraseDups.map (·, sql)
    | none => []

/-- A field is identified by the predicate in a grouped row or by its
one-based primary position in a tuple. Slots never depend on a label.
A role that only the writer fills (Actor.rolesOf) is a field that holds
the caller; in a grouped row its predicate is no field.
The policy vocabulary, derived heads and event predicates are excluded.
A role that says when may be left empty (atOnce).
A fact type read from another role has the fields of its table's page, in
the order of its own page's address. -/
def plan (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (declared entities reserved : List String) (design : List Fact := []) : Form :=
  -- what the fields' designs read, taken once (FieldDesign.design_asked)
  let metadata := FieldDesign.asked (A.S.lits ++ design)
  let names := withheld A
  let allowed := eligibleIn names A
  let writable := fun (k : String) => declared.contains k && !reserved.contains k && allowed k
  let own := Std.HashMap.ofList ((Sql.ownFts m.group fts).map fun (k,_) => (m.own k, k)).reverse
  let typed := Std.HashMap.ofList A.fts.reverse
  let spoken := Std.HashMap.ofList A.says.rd.reverse
  let must := Std.HashSet.ofList (A.S.mcs.map (·.2))
  let filled := Std.HashSet.ofList (A.signed.map (·.1))
  let players := Std.HashMap.ofList fts.reverse
  let across := (m.turned fts).foldl (fun h c =>
    if c.columns.isEmpty || c.holder.isSome then h else h.insert c.own ((c.name, c.roles) :: h.getD c.own []))
    ({} : Std.HashMap String (List (String × List Nat)))
  let paged := Bootstrap.items m.tables
  -- the object types by the names of their tables
  let refs := byName (fun n => some (n.replace " " "")) A.independent
  let nouns := byName (fun n => some (n.replace " " "")) entities
  let rows := m.tables.flatMap fun (table,cs,ks) => Option.getD (dflt := []) do
    let entity := cs.head? == some table && ks == [table]
    let ft := own.getD table ""
    let ref := refs[table]?.getD ""
    let noun := nouns[table]?.getD table
    let editable := cs.tail.filter fun k => writable k && !filled.contains k
    guard (if entity then !editable.isEmpty || (ref != "" && entities.contains ref) else writable ft)
    let fields := if entity then editable.filterMap fun k => do
        let ns ← players[k]?
        let j ← m.group k ns
        -- a subtype in its supertype's table needs its own facts, and an instance of the supertype may be none of it
        let required := must.contains (k,j) && (ns[j]?).any (String.join · == table)
        let mode := if ns.length == 1 then "flag" else if j == 0 then "forward" else "reverse"
        let reading := match spoken[k]? with
          | some (h, mids, t, _) =>
            -- render already supplies the noun at each role.
            " ".intercalate ((h :: mids ++ [t]).filter (!·.isEmpty))
          | none => k
        let label := reading
        let other := " ".intercalate ((ns[1-j]?).getD [])
        return Obj.q [.a k, .a label, .a mode, tv required, FieldDesign.descriptor metadata other (mode == "flag") k, F]
      else (typed.getD ft []).mapIdx fun i n =>
        let own := A.signed.contains (ft, i)
        let when_ := !own && FieldDesign.isMoment metadata n
        Obj.q [.a (toString (i+1)), .a n, .a "role", tv !when_, if own then FieldDesign.own metadata n else
          if when_ then FieldDesign.moment metadata n else FieldDesign.descriptor metadata n, tv own]
    let tests := (if entity then [table] else cs).mapIdx fun i c => Sql.quote c ++ " = " ++ Sql.param i
    let duplicate := "SELECT 1 FROM " ++ Sql.quote table ++ " WHERE " ++ " AND ".intercalate tests
    let blocked := if entity then blockers m fts A table editable else ""
    let targets := [table, if entity then noun else ft].eraseDups
    let order := if entity then [] else (List.range fields.length).map fun i => Obj.a (toString (i+1))
    -- the object type whose instance a page of the fact type begins with, where it has a page
    let of_ := fun (i : Nat) => if entity then "" else
      let t := m.player (players.getD ft []) i
      if paged.contains t then t else ""
    let next := if entity then (A.counted.lookup noun).getD "" else ""
    let named := if next.isEmpty then FieldDesign.descriptor metadata noun else FieldDesign.counter metadata noun
    let row := fun (page : String) (fields : List Obj) (of_ : String) => Obj.q [.a page, .q [.a ft, .q fields, .a ref,
      .q (targets.map .a), .a blocked, .a duplicate, .a noun, named, .a table, .q order, .a of_, .a next]]
    return row table fields (of_ 0) :: (across.getD table []).map fun (page, roles) =>
      row page (roles.filterMap (fields[·]?)) (of_ (roles.headD 0))
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  .comp (.cond (.prim "null") empty (atF 2 (.sel 1))) (lookup (.prim "id") (.const ix))

private def intersects (xs ys : Form) : Form :=
  neg (nullF (keep (has (.sel 1) (.sel 2)) (bin "distr" xs ys)))

private def granted (scope targets : Form) (slot : Nat) :=
  either (atF 1 scope) (intersects targets (atF slot scope))

/-- Over ⟨scope, field⟩. Explicit restrictions on a predicate take
precedence over the table grant, including on a form's initial value. -/
def fieldGate (unrestricted readGrant readReserved writeGrant writeReserved : Form) : Form :=
  either unrestricted (both (either (neg readReserved) readGrant) (either (neg writeReserved) writeGrant))

def fieldAllowed (allow specific : Nat) : Form :=
  let key := atF 1 (.sel 2)
  let permission := fun i => has key (atF i (.sel 1))
  fieldGate (atF 1 (.sel 1)) (permission 2) (permission 4) (permission allow) (permission specific)

private def fieldsFor (scope planF : Form) (allow specific : Nat) : Form :=
  let fields := atF 2 planF
  .cond (eqF (atF 1 planF) (text ""))
    (project (.sel 2) (keep (fieldAllowed allow specific) (bin "distl" scope fields))) fields

-- ⟨field, indexed facts⟩ → value of the other role, or the unary truth marker.
private def initial : Form :=
  let row := atF 1 (atF 2 (atF 1 (.sel 2)))
  let mode := atF 3 (.sel 1)
  let present := Form.cond (eqF mode (text "flag")) (text "T")
    (.cond (eqF mode (text "forward")) (atF 2 row) (atF 1 row))
  .comp (.cond (nullF (.sel 2)) (text "") present)
    (.pair (.sel 1) (lookup (atF 1 (.sel 1)) (.sel 2)))

def wireField : Form :=
  listF [atF 1 (.sel 1), atF 2 (.sel 1), .sel 2, atF 4 (.sel 1)]

/-- Field identities and their pre-edit values travel back as the
witness. They convey no authority. Deletes submit no editable fields. -/
def assemble (op title confirmation : String) : Form :=
  let address := listF [text "submit", atF 1 (.sel 1), text op, .sel 2]
  listF [prop "operation" (text op), prop "title" (text title), prop "submit" address,
    prop "fields" (if op == "delete" then empty else atF 2 (.sel 1)), prop "confirmation" (text confirmation)]

def command (op title confirmation : String) : Form :=
  -- ⟨path, populated fields⟩
  .comp (assemble op title confirmation) (.pair (.prim "id")
    (.comp (.alpha (.pair (.sel 1) (.sel 3))) (.sel 2)))

/-- Lazy branches keep a denied delete from issuing its blocker query. -/
def gate (readable writable usable yes no : Form) : Form :=
  .cond (both readable writable) (.cond usable yes no) no

/-- Over ⟨caller, ⟨field, value⟩⟩: whether a role that only the writer fills holds somebody else. -/
private def anothers : Form :=
  both (atF 6 (atF 1 (.sel 2))) (neg (eqF (atF 2 (.sel 2)) (.sel 1)))

/-- Over ⟨caller, field⟩: the field's design, whose one choice is the caller where only the writer fills it. -/
private def designed : Form :=
  let design := atF 5 (.sel 2)
  .pair (atF 1 (.sel 2)) (.cond (atF 6 (.sel 2))
    (cat (listF [atF 1 design, prop "Items" (listF [.sel 1])]) (tail (tail design))) design)

/-- Attach the design only after projection. The witness is unchanged. -/
def decorate : Form := bin "concat" (.sel 1) (listF [prop "design" (.sel 2)])

-- ⟨db, access, resource, caller, plan⟩
private def offer (op title confirmation : String) (allow specific : Nat) : Form :=
  let scope := Form.sel 2
  let path := val 3 (.sel 3)
  let caller := Form.sel 4
  let p := Form.sel 5
  let entity := eqF (atF 1 p) (text "")
  let fields := fieldsFor scope p allow specific
  let independent := neg (eqF (atF 3 p) (text ""))
  let creating := op == "create"
  let deleting := op == "delete"
  let writable := granted scope (atF 4 p) allow
  let readable := granted scope (atF 4 p) 2
  let blocked := atF 5 p
  let safe := Form.cond (eqF blocked (text "")) (.const T)
    (nullF (unary "sqlite:query" (listF [.sel 1, blocked, tail path])))
  -- a fact that somebody else wrote is theirs to change
  let mine := Form.cond entity (.const T) (nullF (keep anothers (bin "distl" caller (zip fields (tail path)))))
  let usable := if deleting then Form.cond (eqF fields (atF 2 p)) (.cond mine safe (.const F)) (.const F)
    else if creating then either independent (neg (nullF fields))
    else Form.cond (nullF fields) (.const F) mine
  let ix := bin "theta:keyed" (num 1) (val 6 (.sel 3))
  -- a fact entered in an entity's list has the entity in its role
  let values := if creating then
      project (.cond (atF 6 (atF 1 (.sel 2))) (.sel 1) (atF 2 (.sel 2))) (bin "distl" caller (zip fields
        (bin "theta:take" (cat (tail path) (project (text "") fields)) (unary "length" fields)))) else
    Form.cond entity (project initial (bin "distr" fields ix)) (tail path)
  let populated := project wireField (zip fields values)
  -- an id that the store gives may be left empty
  let key := listF [text "id", atF 7 p, text "", eqF (atF 12 p) (text "")]
  let shown := if creating then Form.cond entity (prepend key populated) populated else populated
  let rows := project designed (bin "distl" caller fields)
  let descriptors := if deleting then empty else if creating then
      Form.cond entity (prepend (.pair (text "id") (atF 8 p)) rows) rows
    else rows
  let described := Form.comp decorate (.pair (.comp (command op title confirmation) (.pair path shown))
    (.comp FieldDesign.withReturns descriptors))
  gate readable writable usable (listF [described]) empty

/-- The same projection is used on a GET and inside submit. -/
def menu : Form :=
  let path := val 3 (.sel 3)
  let kind := val 2 (.sel 3)
  let p := Form.comp (.prim "app:editPlan") (atF 1 path)
  let add := offer "create" "Create" "" 3 5
  let save := offer "update" "Save changes" "" 6 7
  let remove := offer "delete" "Delete" "Delete this entry?" 8 9
  let choices := Form.cond (has kind (.const (.q [.a "collection", .a "prefix"]))) add (cat save remove)
  let eligible := has kind (.const (.q [.a "collection", .a "prefix", .a "item", .a "fact"]))
  .cond eligible (.comp (.cond (nullF (.sel 5)) empty choices)
    (bin "apndr" (.prim "id") p)) empty

-- ⟨⟨key, value⟩, ⟨id, indexed descriptors⟩⟩
private def mode : Form :=
  atF 3 (atF 1 (lookup (atF 1 (.sel 1)) (atF 2 (.sel 2))))

/-- Restore conceptual role order before submitting a grouped fact. -/
def tuple : Form :=
  -- ⟨predicate, id, value, mode⟩
  .cond (eqF (.sel 4) (text "flag")) (.pair (.sel 1) (.sel 2))
    (.cond (eqF (.sel 4) (text "reverse")) (listF [.sel 1, .sel 3, .sel 2])
      (listF [.sel 1, .sel 2, .sel 3]))

private def grouped (bindings : Form) : Form :=
  let filled := keep (neg (eqF (atF 2 (.sel 1)) (text ""))) bindings
  project (.comp tuple (listF [atF 1 (.sel 1), atF 1 (.sel 2), atF 2 (.sel 1), mode])) filled

private def refused (message : String) := listF [text "refused", listF [listF [text message]]]
private def stale := Form.pair (text "stale") empty

-- ⟨request, plan⟩ after exact offer and field validation
private def perform (ik : String) (signed : List (String × Nat)) : Form :=
  let arg := fun i => Form.comp (argF i) (.sel 1)
  let p := fun i => atF i (.sel 2)
  let db := atF 1 (.sel 1)
  let path := arg 1
  let op := arg 2
  let creating := eqF op (text "create")
  let deleting := eqF op (text "delete")
  let entity := eqF (p 1) (text "")
  let ref := neg (eqF (p 3) (text ""))
  let key := Form.cond creating (atF 2 (atF 1 (arg 4))) (atF 2 path)
  let descriptors := Form.pair key (bin "theta:keyed" (num 1) (p 2))
  let bindings := fun pairs => bin "distr" pairs descriptors
  let changed := bindings (.cond creating (tail (arg 4)) (arg 4))
  let invalid := both (eqF mode (text "flag"))
    (neg (has (atF 2 (.sel 1)) (.const (.q [.a "", T]))))
  let id := Form.cond ref (listF [listF [text ik, key, p 3]]) empty
  -- the values that pairs give the roles, in the order of the reading
  let told := fun pairs => project (atF 2 (atF 1 (lookup (.sel 1) (.sel 2)))) (bin "distr" (p 10) (bin "theta:keyed" (num 1) pairs))
  let values := told (arg 4)
  let here := told (zip (project (.sel 1) (p 2)) (tail path))
  let before := Form.cond entity (cat (grouped (bindings (arg 3))) (.cond deleting id empty))
    (listF [prepend (p 1) here])
  let after := Form.cond entity (cat (grouped changed) (.cond creating id empty))
    (listF [prepend (p 1) values])
  let adds := Form.cond deleting empty after
  let drops := Form.cond creating empty before
  -- a fact entered in an instance's list leads back to the instance
  let within := both creating (both (neg (eqF (p 11) (text ""))) (neg (nullF (tail path))))
  let dest := Form.cond deleting (listF [p 9]) (.cond within (listF [p 11, atF 2 path])
    (prepend (p 9) (.cond entity (listF [key]) values)))
  let conflict := unary "sqlite:query" (listF [db, p 6, .cond entity (listF [key]) values])
  let checkNew := Form.cond deleting (.const F) (.cond creating (.const T)
    (.cond entity (.const F) (neg (eqF here values))))
  let ok := Form.cond entity (.cond deleting (.const T)
      (both (nullF (keep invalid changed)) (either ref (neg (nullF adds))))) (.const T)
  let write := Actor.signedF signed (atF 2 (.sel 1)) (cat adds drops) (unary "app:edit" (listF [db, adds, drops]))
  let verdict := Form.cond ok (.cond checkNew (.cond (nullF conflict) write stale) write)
    (refused "Supply at least one fact. Use T or blank for a unary fact.")
  .pair verdict dest

/-- Keep unchanged fields out of the dependency search. An insert uses
the same additive path as assert, including its signed fallback. -/
def edit (A : App) : Form :=
  let diff := listF [.sel 1, .comp diffF (.pair (.sel 2) (.sel 3)), .comp diffF (.pair (.sel 3) (.sel 2))]
  let unchanged := listF [text "committed", empty, empty]
  let insert := Form.cond (nullF (.sel 2)) unchanged (.comp (writeF A) (.pair (.sel 1) (.sel 2)))
  .comp (.cond (nullF (.sel 3)) insert (.prim "app:change")) diff

/-- Address equality includes the complete current witness. Match exactly
one fresh command before interpreting a field or invoking the writer. -/
def sameAddress := eqF (.sel 1) (val 3 (.sel 2))

def matching : Form :=
  project (.sel 2) (keep sameAddress (.prim "distl"))

def sameKeys := eqF (project (.sel 1) (.sel 2)) (project (.sel 1) (.sel 1))

-- ⟨advertised fields, supplied pairs⟩
def validFields : Form :=
  let missing := both (atF 4 (.sel 1)) (eqF (atF 2 (.sel 2)) (text ""))
  .cond sameKeys (nullF (keep missing (.prim "theta:zip"))) (.const F)

-- Both lists follow the same authorized order. Never read a descriptor
-- supplied by the client. A missing or swapped design fails closed.
def validDesign : Form :=
  let valid := Form.comp FieldDesign.validValue (.pair (atF 2 (.sel 1)) (atF 2 (.sel 2)))
  .cond sameKeys (nullF (keep (neg valid) (.prim "theta:zip"))) (.const F)

def uniqueOffer (yes no : Form) : Form :=
  .cond (eqF (unary "length" (.sel 2)) (num 1)) yes no

private def read (db caller path : Form) :=
  unary "verb:resource" (listF [db, caller, listF [path]])

/-- A submission with a value for each field that it was offered: one it leaves out keeps the value it was offered with. One
that names a field it was not offered, or one field twice, stays as it is, and is refused. A deletion has no fields. -/
def completed : Form :=
  let witness := argF 3
  let given := Form.cond (bin "gt" (unary "length" (.sel 3)) (num 3)) (argF 4) empty
  let known := nullF (keep (neg (has (.sel 1) (.sel 2))) (bin "distr" (project (.sel 1) given) (project (.sel 1) witness)))
  -- Over ⟨⟨field, the value it was offered with⟩, the values given⟩.
  let value := Form.comp (.cond (nullF (.sel 2)) (.sel 1) (atF 1 (.sel 2))) (.pair (.sel 1) (lookup (atF 1 (.sel 1)) (.sel 2)))
  let whole := project value (bin "distr" witness (bin "theta:keyed" (num 1) given))
  let once := eqF (unary "length" (bin "theta:keyed" (num 1) given)) (unary "length" given)
  .cond (either (eqF (argF 2) (text "delete")) (neg (both known once))) (.prim "id")
    (listF [.sel 1, .sel 2, listF [argF 1, argF 2, argF 3, whole]])

/-- Over ⟨request, plan⟩: the request, with the present moment for each role of the fact that says when and was left
empty, and the next number for the id of a new entity that the store numbers. Each is asked for here alone, so the
fact and the page it leads to name one moment and one id. A field of an entity's row that is left empty is no fact, and
stays so. -/
def atOnce : Form :=
  let entity := eqF (atF 1 (.sel 2)) (text "")
  let arg := fun i => Form.comp (argF i) (.sel 1)
  let blank := both (eqF (atF 2 (.sel 1)) (text "")) (.comp FieldDesign.momentF (atF 5 (.sel 2)))
  let filled := project (.cond blank (.pair (atF 1 (.sel 1)) (unary "clock" empty)) (.sel 1)) (zip (arg 4) (atF 2 (.sel 2)))
  let given := fun fields => listF [atF 1 (.sel 1), atF 2 (.sel 1), listF [arg 1, arg 2, arg 3, fields]]
  let next := atF 1 (atF 1 (unary "sqlite:query" (listF [atF 1 (.sel 1), atF 12 (.sel 2), empty])))
  let numbered := both (eqF (arg 2) (text "create")) (both (neg (eqF (atF 12 (.sel 2)) (text "")))
    (eqF (atF 2 (atF 1 (arg 4))) (text "")))
  .cond (eqF (arg 2) (text "delete")) (.sel 1) (.cond entity
    (.cond numbered (given (prepend (.pair (text "id") next) (tail (arg 4)))) (.sel 1)) (given filled))

private def submitted (ik : String) (signed : List (String × Nat)) : Form :=
  let address := listF [text "submit", argF 1, argF 2, argF 3]
  -- Only the pre-write menu omits collection links. The resulting resource
  -- (including a collection after deletion or refusal) is always complete.
  let choices := unary "app:offers" (listF [dbF, .sel 2, listF [argF 1]])
  let offers := Form.comp matching (.pair address choices)
  -- ⟨request, matches⟩
  let path := Form.comp (argF 1) (.sel 1)
  let fields := Form.comp (argF 4) (.sel 1)
  let planF := unary "app:editPlan" (atF 1 path)
  let matchesFields := Form.comp validFields (.pair (val 4 (atF 1 (.sel 2))) fields)
  let conforms := Form.comp validDesign (.pair (val 6 (atF 1 (.sel 2))) fields)
  let checked := Form.cond matchesFields conforms (.const F)
  let attempt := uniqueOffer
    (.cond checked (.comp (perform ik signed) (.comp (.pair atOnce (.sel 2)) (.pair (.sel 1) planF)))
      (.pair (refused "Supply the displayed fields in order, including every required value. Use an offered choice where specified.") path))
    (.pair stale path)
  -- ⟨request, ⟨verdict, destination⟩⟩
  let verdict := atF 1 (.sel 2)
  let outcome := atF 1 verdict
  let committed := eqF outcome (text "committed")
  let failed := eqF outcome (text "refused")
  let status := Form.cond committed (text "200") (.cond failed (text "422") (text "409"))
  let refresh := fun target => read (atF 1 (.sel 1)) (atF 2 (.sel 1)) target
  let updated := refresh (.cond committed (atF 2 (.sel 2)) path)
  -- A delete may have a readable item but no permission to list its parent.
  let result := Form.comp (.cond (both (.comp committed (.sel 1)) (eqF (val 2 (.sel 2)) (text "error")))
    (.comp (refresh empty) (.sel 1)) (.sel 2)) (.pair (.prim "id") updated)
  let reasons := project (listF [.sel 1]) (atF 2 verdict)
  let answer := flatten [listF [prop "status" status], tail result,
    listF [prop "outcome" outcome, prop "details" (.cond failed reasons empty)]]
  .comp answer (.comp (.pair (.sel 1) attempt) (.pair (.prim "id") offers))

def submit (ik : String) (signed : List (String × Nat)) : Form := .comp (submitted ik signed) completed

end Core.Serve.Crud

namespace Core.Serve.Commands

/-- Select the judged assertion at compilation time. A server that exposes
only submit can keep the underlying transition write private. -/
def submitWith (A : App) (assertName : String) (moments : List String := []) : Form :=
  .cond (.comp (.prim "atom") (argF 1)) (.comp (transitionSubmitWith assertName) (.comp (nowF A moments) (ownF A)))
    (Crud.submit A.ik A.signed)

def submit (A : App) (moments : List String := []) : Form := submitWith A "verb:assert" moments

end Core.Serve.Commands
