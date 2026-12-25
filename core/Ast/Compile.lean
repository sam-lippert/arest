import Ast.Step
/-! To compile is to fill the relations of the metamodel from the sentences, to map them (`layout`), and to state the facts
among the sentences as one step. -/
namespace Ast
open Sq

/-! ### Types -/

def addType (file : Store) (kind name : String) : Store :=
  let ps := Text.split name "("
  let n := Text.strip (ps.headD "")
  let parts := match drop 1 ps with
    | [] => []
    | p :: _ => each (fun p => let p := Text.strip p; Ob.ofText (if Text.starts p "." then Text.rest p 1 else p)) (Text.split ((Text.split p ")").headD "") ",")
  let ws := each Ob.ofText (Text.split n " ")
  file.addRow "Object Type" (.ofList [n, kind, .ofList ws, ws.headD .nil, .ofList parts])

/-- A sentence that declares a type, or φ. -/
def declareType (file : Store) (s : Ob) : Option Store :=
  if !(s.part 1).isNil then none else
  let t := say (s.part 2).items
  if Text.ends t " is an entity type" then some (addType file "entity" (Text.butLast t 18))
  else if Text.ends t " is a value type" then some (addType file "value" (Text.butLast t 16))
  else match Text.split t " is a subtype of " with
    | [a, b] =>
      let ws := each Ob.ofText (Text.split a " ")
      let file := if file.isType a then file else file.addRow "Object Type" (.ofList [a, .nil, .ofList ws, ws.headD .nil, .nil])
      some (file.addRow "Subtype" (.ofList [a, b]))
    | _ => none
/-- 'Teaching objectifies 'Academic teaches Subject'': its instances are the facts of that fact type, identified by their roles. -/
def declareObject (file : Store) (s : Ob) : Option Store := match splitAt "objectifies" [] (s.part 2).items with
  | (ws, [q]) :: _ =>
    if q.atomic || ws.isEmpty then none else
    let name := Ob.ofText (say ws)
    let f := q.part 2
    let parts := each (·.part 2) (names (units 1000 .nil (mentions file 1000 (each Ob.ofText (Text.split f.shown " ")))))
    some ((file.addRow "Object Type" (.ofList [name, "entity", .ofList ws, ws.headD .nil, .ofList parts])).addRow "Objectifies" (.ofList [name, f, sayAll s]))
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

def declareReading (file : Store) (s : Ob) (us : List Ob) : Store :=
  match splitAt "/" [] (us ++ [Ob.ofText "/"]) with
  | [] => file
  | _ =>
    let parts := (fold (fun (out : List (List Ob) × List Ob) u => if u.is "/" then (out.1 ++ [out.2], []) else (out.1, out.2 ++ [u])) ([], []) (us ++ [Ob.ofText "/"])).1
    let first := parts.headD []
    let ts := each (·.part 2) (names first)
    let f := Ob.ofText (Text.join " " (each (fun u => if isMention u then (u.part 2).shown else unbound u) first))
    let file := if (file.rows "Fact Type" [(1, f)]).isEmpty then
        fold (fun file (i, t) => file.addRow "Role" (.ofList [f, .ofNat i, t])) (file.addRow "Fact Type" (.ofList [f, s.part 3])) (numbered ts)
      else file
    fold (fun file (i, us) =>
      let us' := each (·.part 2) (names us)
      file.addRow "Reading" (.ofList [template us, f, .ofList (if i == 1 then upTo ts.length else orderOf ts us'), .ofList us',
        Text.join " " (each (fun u => if isMention u then "_" else u.shown) us)])) file (numbered parts)

/-! ### Rules, constraints and facts -/

structure Said where
  d : Store
  file : Store
  /-- what the sentences state, and those that nothing is read from -/
  facts : List Ob := []
  unread : List String := []

def declareRest (x : Said) (s us : Ob) : Said :=
  let w : World := { d := x.d, file := x.file, old := .empty }
  let text := Ob.ofText (sayAll s)
  let bad := { x with unread := text.shown :: x.unread }
  if !(s.part 1).isNil then match ruleOf x.file w us.items with
    | some (f, o) =>
      let file := x.file.addRow "Rule" (.ofList [text, f])
      { x with d := x.d.store text o, file := if file.isType f then file.addRow "Constraint" (.ofList [asDefined f, "necessary", text]) else file }
    | none => bad
  else match constraintOf x.file w us.items with
    | some o =>
      let file := fold (fun (file : Store) (r : Ob) => file.addRow (r.part 1) (r.part 2)) (x.file.addRow "Constraint" (.ofList [text, "necessary", text])) (gives o)
      { x with d := x.d.store text o, file }
    | none => match factOf x.file us.items with
      | some (f, vs) => { x with facts := change "+" f vs :: x.facts }
      | none => bad

/-- What the sentences of a text say, added to the relations of the metamodel. -/
def take' (x : Said) (text : String) : Said :=
  let taken := fun (f : Store → Ob → Option Store) (file : Store) (ss : List Ob) =>
    let (file, out) := fold (fun (file, out) s => match f file s with
      | some file => (file, out)
      | none => (file, s :: out)) (file, []) ss
    (file, out.reverse)
  let (file, ss) := taken declareType x.file (sentences text)
  let (file, ss) := taken declareObject file ss
  let (file, ss) := fold (fun (file, out) s =>
    let us := units 1000 .nil (mentions file 1000 (s.part 2).items)
    if (s.part 1).isNil && isReading us then (declareReading file s us, out) else (file, (s, Ob.ofList us) :: out)) (file, []) ss
  -- until the mapping gives it a place, a name is an object of its kind and no more
  let named := fun (kind : String) (d : Store) (row : Ob) => if d.has (row.part 1) then d else d.store (row.part 1) (.ofList [kind])
  let d := fold (named "fact") (fold (named "type") x.d (file.rows "Object Type" [])) (file.rows "Fact Type" [])
  fold (fun x (s, us) => declareRest x s us) { x with d, file } ss.reverse

/-- The sentences whose rule or constraint has a path that leaves something open that nothing gives. -/
def unbounded (w : World) : List Ob :=
  let cannot := fun (path : List Ob) (n : Nat) => (w.able path (blank n)).isNone
  each (·.part 1) (keep (fun r => let n := ((w.look (r.part 1)).part 2).items.length; cannot [.ofList (r.part 1 :: upTo n)] n) (w.file.rows "Rule" [])
    ++ keep (fun r => any (fun dn => cannot (dn.part 2).items (dn.part 1).number) (asks (w.look (r.part 1)) w)) (w.file.rows "Constraint" []))

/-- The state of an app: its cells, and FILE with the facts that its sentences state. -/
def compile (library text : String) : Outcome × Store × List String :=
  let x := take' { d := .empty, file := .empty } library
  let file := fold (fun (file : Store) (r : Ob) => file.addRow "Library" (.ofList [r.part 1])) x.file (x.file.rows "Fact Type" [])
  let x := take' { x with file } text
  let (d, file) := layout x.d x.file
  let o := match unbounded { d, file, old := .empty } with
    | [] => step d file x.facts.reverse
    | ss => { accepted := false, file, lines := each (fun s => "nothing gives all that this speaks of: " ++ s.shown) ss }
  (o, d.store "FILE" (.ofStore o.file), x.unread.reverse)

end Ast
