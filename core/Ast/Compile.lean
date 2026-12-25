import Ast.Step
/-! To compile is to fill the relations of the metamodel from the sentences, to map them (`layout`), and to state the facts
among the sentences as one step. -/
namespace Ast
open Sq

/-! ### Types -/

def addType (schema : Store) (kind name : String) : Store :=
  let ps := Text.split name "("
  let n := Text.strip (ps.headD "")
  let parts := match drop 1 ps with
    | [] => []
    | p :: _ => each (fun p => let p := Text.strip p; Ob.ofText (if Text.starts p "." then Text.rest p 1 else p)) (Text.split ((Text.split p ")").headD "") ",")
  let ws := each Ob.ofText (Text.split n " ")
  schema.addRow "Object Type" (.ofList [n, kind, .ofList ws, ws.headD .nil, .ofList parts])

/-- A sentence that declares a type, or φ. -/
def declareType (schema : Store) (s : Ob) : Option Store :=
  if !(s.part 1).isNil then none else
  let t := say (s.part 2).items
  if Text.ends t " is an entity type" then some (addType schema "entity" (Text.butLast t 18))
  else if Text.ends t " is a value type" then some (addType schema "value" (Text.butLast t 16))
  else match Text.split t " is a subtype of " with
    | [a, b] =>
      let ws := each Ob.ofText (Text.split a " ")
      let schema := if schema.isType a then schema else schema.addRow "Object Type" (.ofList [a, .nil, .ofList ws, ws.headD .nil, .nil])
      some (schema.addRow "Subtype" (.ofList [a, b]))
    | _ => none
/-- 'Teaching objectifies 'Academic teaches Subject'': its instances are the facts of that fact type, identified by their roles. -/
def declareObject (schema : Store) (s : Ob) : Option Store := match splitAt "objectifies" [] (s.part 2).items with
  | (ws, [q]) :: _ =>
    if q.atomic || ws.isEmpty then none else
    let name := Ob.ofText (say ws)
    let f := q.part 2
    let parts := each (·.part 2) (names (units 1000 .nil (mentions schema 1000 (each Ob.ofText (Text.split f.shown " ")))))
    some ((schema.addRow "Object Type" (.ofList [name, "entity", .ofList ws, ws.headD .nil, .ofList parts])).addRow "Objectifies" (.ofList [name, f, sayAll s]))
  | _ => none

/-! ### Fact types -/

/-- Words that no reading has: they say something of the names around them. -/
def binding : List String := ["if", "iff", "and", "or", "where", "who", "that", "which", "itself", "not", "is", "each"]
def isReading (us : List Ob) : Bool :=
  let ms := names us
  !ms.isEmpty && all (fun m => (m.part 3).isNil && (m.part 4).isNil && ((m.part 5).isNil)) ms
  && all (fun u => isMention u || (u.atomic && !attaches u && !u.is "(")) us
  && !any (fun u => u.atomic && (u.is "if" || u.is "iff" || u.is "and" || u.is "or" || u.is "itself")) us
  && startsMention us && us.length > 1

/-- The role that each name of another reading fills: the first one of its type that is not taken, from the other end where the
names are the same. -/
def orderOf (ts us : List Ob) : List Ob :=
  if ts.length == 2 && Ob.ofList ts == .ofList us then [2, 1] else
  (fold (fun (out : List Ob × List (Nat × Ob)) u => match find? (fun (_, t) => t == u) out.2 with
    | some (i, _) => (out.1 ++ [Ob.ofNat i], keep (fun (j, _) => i != j) out.2)
    | none => out) ([], numbered ts) us).1

def declareReading (schema : Store) (s : Ob) (us : List Ob) : Store :=
  match splitAt "/" [] (us ++ [Ob.ofText "/"]) with
  | [] => schema
  | _ =>
    let parts := (fold (fun (out : List (List Ob) × List Ob) u => if u.is "/" then (out.1 ++ [out.2], []) else (out.1, out.2 ++ [u])) ([], []) (us ++ [Ob.ofText "/"])).1
    let first := parts.headD []
    let ts := each (·.part 2) (names first)
    let f := Ob.ofText (Text.join " " (each (fun u => if isMention u then (u.part 2).shown else unbound u) first))
    let schema := if (schema.rows "Fact Type" [(1, f)]).isEmpty then
        fold (fun schema (i, t) => schema.addRow "Role" (.ofList [f, .ofNat i, t])) (schema.addRow "Fact Type" (.ofList [f, s.part 3])) (numbered ts)
      else schema
    fold (fun schema (i, us) =>
      let us' := each (·.part 2) (names us)
      schema.addRow "Reading" (.ofList [template us, f, .ofList (if i == 1 then upTo ts.length else orderOf ts us'), .ofList us',
        Text.join " " (each (fun u => if isMention u then "_" else u.shown) us)])) schema (numbered parts)

/-! ### Rules, constraints and facts -/

structure Said where
  d : Store
  schema : Store
  /-- what the sentences state, and those that nothing is read from -/
  facts : List Ob := []
  unread : List String := []

def declareRest (x : Said) (s us : Ob) : Said :=
  let w : World := { d := x.d, schema := x.schema, file := .empty, old := .empty }
  let text := Ob.ofText (sayAll s)
  let bad := { x with unread := text.shown :: x.unread }
  if !(s.part 1).isNil then match ruleOf x.schema w us.items with
    | some (f, o) =>
      let schema := x.schema.addRow "Rule" (.ofList [text, f])
      { x with d := x.d.store text o, schema := if schema.isType f then schema.addRow "Constraint" (.ofList [asDefined f, "necessary", text]) else schema }
    | none => bad
  else match constraintOf x.schema w us.items with
    | some o =>
      let schema := fold (fun (schema : Store) (r : Ob) => schema.addRow (r.part 1) (r.part 2)) (x.schema.addRow "Constraint" (.ofList [text, "necessary", text])) (gives o)
      { x with d := x.d.store text o, schema }
    | none => match factOf x.schema us.items with
      | some (f, vs) => { x with facts := change "+" f vs :: x.facts }
      | none => bad

/-- What the sentences of a text say, added to the relations of the metamodel. -/
def take' (x : Said) (text : String) : Said :=
  let taken := fun (f : Store → Ob → Option Store) (schema : Store) (ss : List Ob) =>
    let (schema, out) := fold (fun (schema, out) s => match f schema s with
      | some schema => (schema, out)
      | none => (schema, s :: out)) (schema, []) ss
    (schema, out.reverse)
  let (schema, ss) := taken declareType x.schema (sentences text)
  let (schema, ss) := taken declareObject schema ss
  let (schema, ss) := fold (fun (schema, out) s =>
    let us := units 1000 .nil (mentions schema 1000 (s.part 2).items)
    if (s.part 1).isNil && isReading us then (declareReading schema s us, out) else (schema, (s, Ob.ofList us) :: out)) (schema, []) ss
  -- until the mapping gives it a place, a name is an object of its kind and no more
  let named := fun (kind : String) (d : Store) (row : Ob) => if d.has (row.part 1) then d else d.store (row.part 1) (.ofList [kind])
  let d := fold (named "fact") (fold (named "type") x.d (schema.rows "Object Type" [])) (schema.rows "Fact Type" [])
  fold (fun x (s, us) => declareRest x s us) { x with d, schema } ss.reverse

/-- Whether a path can be worked out from nothing: it leaves nothing open that nothing gives. -/
def works (w : World) (path : List Ob) (n : Nat) : Bool := (w.able path (blank n)).isSome
def ruleHolds (w : World) (s : Ob) : Bool := let n := ((w.look s).part 2).items.length; works w [.ofList (s :: upTo n)] n
def constraintHolds (w : World) (s : Ob) : Bool :=
  let o := w.look s
  formed o w && all (fun dn => works w (dn.part 2).items (dn.part 1).number) (asks o w)
/-- What keeps an app from being one: a name that a kind of leg has, and each sentence that can't be kept. -/
def faults (w : World) : List String :=
  each (fun k => "nothing else can be called " ++ k) (keep (fun k => !Text.same (w.look (.ofText k)).kind k) aboutLegs)
    ++ each (fun r => "nothing gives all that this speaks of: " ++ (r.part 1).shown) (keep (fun r => !ruleHolds w (r.part 1)) (w.schema.rows "Rule" []))
    ++ each (fun r => "nothing gives all that this speaks of: " ++ (r.part 3).shown) (keep (fun r => !constraintHolds w (r.part 1)) (w.schema.rows "Constraint" []))

/-- The state of an app, with the facts that its sentences state in FILE. -/
def compile (library text : String) : Outcome × Store × List String :=
  let x := take' { d := .empty, schema := .empty } library
  let schema := fold (fun (schema : Store) (r : Ob) => schema.addRow "Library" (.ofList [r.part 1])) x.schema
    (gather (fun t => x.schema.rows t []) ["Object Type", "Fact Type", "Constraint", "Rule"])
  let x := take' { x with schema } text
  let d := layout x.d x.schema
  let o := match faults (world d) with
    | [] => step d x.facts.reverse
    | ss => { accepted := false, file := .empty, lines := ss }
  (o, d.store "FILE" (.ofStore o.file), x.unread.reverse)

end Ast
