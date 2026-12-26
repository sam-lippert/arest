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
  schema.sayRow 1 "Object Type" (.ofList [n, kind, .ofList ws, ws.headD .nil, .ofList parts])

/-- A sentence that declares a type, or φ. -/
def declareType (schema : Store) (s : Ob) : Option Store :=
  if !(s.part 1).isNil then none else
  let t := say (s.part 2).items
  if Text.ends t " is an entity type" then some (addType schema "entity" (Text.butLast t 18))
  else if Text.ends t " is a value type" then some (addType schema "value" (Text.butLast t 16))
  else match Text.split t " is a subtype of " with
    | [a, b] =>
      let ws := each Ob.ofText (Text.split a " ")
      let schema := schema.sayRow 1 "Object Type" (.ofList [a, .nil, .ofList ws, ws.headD .nil, .nil])
      some (schema.sayRow 2 "Subtype" (.ofList [a, b]))
    | _ => none
/-- 'Teaching objectifies 'Academic teaches Subject'': its instances are the facts of that fact type, identified by their roles, also where another
sentence gives it a reference mode. -/
def declareObject (schema : Store) (s : Ob) : Option Store := match splitAt "objectifies" [] (s.part 2).items with
  | (ws, [q]) :: _ =>
    if q.atomic || ws.isEmpty then none else
    let name := Ob.ofText (say ws)
    let f := q.part 2
    let parts := each (·.part 2) (names (units 1000 .nil (mentions schema 1000 (each Ob.ofText (Text.split f.shown " ")))))
    let schema := schema.sayRow 1 "Object Type" (.ofList [name, "entity", .ofList ws, ws.headD .nil, .ofList parts]) true
    some ((schema.sayRow 2 "Objectifies" (.ofList [name, f, sayAll s])).sayRow 1 "Constraint" (.ofList [asDefined name, "necessary", sayAll s]))
  | _ => none

/-! ### Fact types -/

/-- Whether these are the words and names of a reading. Next to a name none stands that joins it to another. -/
def isReading (us : List Ob) : Bool :=
  let ms := names us
  let joins := fun (u : Ob) => any u.is ["and", "or", "who", "whom", "whose", "which", "that"]
  !ms.isEmpty && all (fun m => (m.part 4).isNil && (m.part 5).isNil) ms
  && all (fun u => isMention u || (u.atomic && !attaches u && !u.is "(" && !isNumber u)) us
  && !any (fun u => any u.is ["if", "iff", "then"]) us && !any (fun (a, b) => isMention a && joins b || isMention b && joins a) (zip us us.tail)
  && us.length > 1 && (aloneOf us).isNone && (adjectivesOf us).isEmpty
  -- what begins with one of these asks for something, or says something of a type
  && !any (fun ws => (startsWith ws us).isSome) [["If"], ["For"], ["It"], ["In"], ["Each"], ["Every"], ["No"], ["Any"], ["Some"], ["The", "possible"], ["The", "values"],
    ["The", "data", "type"]]
/-- A sentence as a reading, if it is one. What starts with a plain name asks for nothing, so a quantifier may be a word there, as in 'Price recurs every
Billing Interval', though not where it says how many there are of what stands behind it. -/
def readingFrom (us : List Ob) : Option (List Ob) :=
  if isReading us then some us
  else match us with
    | m :: _ =>
      let plain := fun (m : Ob) => (m.part 5).isNil || (m.part 5).is "itself" || isArticle (m.part 6) || !((m.part 7).number == 0) || any ((m.part 6).part 1).is ["every", "what"]
      if isMention m && (m.part 5).isNil && all (fun m => (m.part 4).isNil && plain m) (names us) then let us := worded us; if isReading us then some us else none else none
    | [] => none

/-- The role that each name of another reading fills, as in 'Value1 is Value2 plus Value3 / Value2 plus Value3 is Value1': from the other end where two
are called the same. -/
def orderOf (ts us : List Ob) : List Ob :=
  let names := fun (ms : List Ob) => Ob.ofList (each (fun m => .ofList [m.part 2, m.part 3]) ms)
  if ts.length == 2 && names ts == names us then [2, 1] else each Ob.ofNat (rolesFilled ts us)

def declareReading (schema : Store) (s : Ob) (us : List Ob) : Store :=
  match splitAt "/" [] (us ++ [Ob.ofText "/"]) with
  | [] => schema
  | _ =>
    let parts := (fold (fun (out : List (List Ob) × List Ob) u => if u.is "/" then (out.1 ++ [out.2], []) else (out.1, out.2 ++ [u])) ([], []) (us ++ [Ob.ofText "/"])).1
    let first := parts.headD []
    let ts := each (·.part 2) (names first)
    let f := Ob.ofText (Text.join " " (each (fun u => if isMention u then (u.part 2).shown else unbound u) first))
    let schema := fold (fun schema (i, t) => schema.sayRow 2 "Role" (.ofList [f, .ofNat i, t])) (schema.sayRow 1 "Fact Type" (.ofList [f, s.part 3])) (numbered ts)
    fold (fun schema (i, us) =>
      schema.sayRow 2 "Reading" (.ofList [template us, f, .ofList (if i == 1 then upTo ts.length else orderOf (names first) (names us)), .ofList (each (·.part 2) (names us)),
        Text.join " " (each (fun u => if isMention u then "_" else u.shown) us)])) schema (numbered parts)

/-! ### Rules, constraints and facts -/

structure Said where
  d : Store
  schema : Store
  /-- what the sentences state, and those that nothing is read from -/
  facts : List Ob := []
  unread : List String := []

/-- A constraint of a sentence, and what it supplies: with a mark on the sentence the facts of what that speaks of first, and else those of a derived
fact type. -/
def declareOne (mode mark text : Ob) (os : List Ob) (x : Said) (i : Nat) (o : Ob) : Said :=
  let name := if i < 2 then text else Ob.ofText (text.shown ++ " (" ++ (Ob.ofNat i).shown ++ ")")
  let w : World := { d := x.d, schema := x.schema, file := .empty, old := .empty }
  let derived := fun (y : Ob) => !mark.isNil || any (fun r => !(r.part 2).isNil) (x.schema.rows "Fact Type" [(1, y.part 1)])
  let mode : Ob := if any (fun y => !(repeats (y.part 1)).isNil) (supplies o w) then "necessary" else mode
  let f := (if mode.is "necessary" then (find? derived (supplies o w)).getD .nil else .nil).part 1
  let schema := fold (fun (schema : Store) (r : Ob) => schema.sayRow (r.part 2).items.length (r.part 1) (r.part 2)) (x.schema.sayRow 1 "Constraint" (.ofList [name, mode, text])) (gives o os)
  let schema := if f.isNil then schema else schema.sayRow 2 "Rule" (.ofList [name, f, mark])
  { x with d := x.d.store name o, schema := if !f.isNil && schema.isType f then schema.sayRow 1 "Constraint" (.ofList [asDefined f, "necessary", text]) else schema }
/-- What leads on by one or more facts of a fact type, as a derived fact type, where a constraint speaks of it. -/
def declareRepeated (schema : Store) (o : Ob) : Store :=
  let c := (o.part 3).part 1
  let f := repeats c
  if !(o.part 1).is "subset" || f.isNil || !(schema.rows "Fact Type" [(1, c)]).isEmpty then schema else
    fold (fun (schema : Store) (i, t) => schema.addRow "Role" (.ofList [c, .ofNat i, t])) (schema.addRow "Fact Type" (.ofList [c, "*"])) (numbered (schema.rolesOf f))
/-- 'The data type of Position is integer': ⟨type, data type⟩. -/
def dataTypeOf (us : List Ob) : Option Ob := match startsWith ["the", "data", "type", "of"] us with
  | some (t :: i :: d) => if isMention t && i.is "is" && !d.isEmpty && all Ob.atomic d then some (.ofList [t.part 2, say d]) else none
  | _ => none
def declareRest (x : Said) (s us : Ob) : Said :=
  let w : World := { d := x.d, schema := x.schema, file := .empty, old := .empty }
  let text := Ob.ofText (sayAll s)
  let mark := s.part 1
  let (mode, words) := modality [] (lowerFirst us.items)
  if mode.isNil then (if supposed w words then x else { x with unread := text.shown :: x.unread }) else
  match dataTypeOf words with
  | some row => { x with schema := x.schema.sayRow 1 "Data Type" row }
  | none =>
  let os := match (if mark.isNil then none else ruleOf w words) with
    | some o => some [o]
    | none => constraintsOf w words
  match os with
  | some os =>
    if !mark.isNil && all (fun o => (supplies o w).isEmpty) os then { x with unread := text.shown :: x.unread }
    else fold (fun x (i, o) => declareOne mode mark text os x i o) { x with schema := fold declareRepeated x.schema os } (numbered os)
  | none => match (if mark.isNil then factOf x.schema us.items else none) with
    | some (f, vs) =>
      -- which function gives the facts of a fact type is said of the schema
      if f.is "Function has Implementation" && !(x.schema.rows "Fact Type" [(1, vs.headD .nil)]).isEmpty then { x with schema := x.schema.sayRow 1 "Implementation" (.ofList vs) }
      else { x with facts := change "+" f vs :: x.facts }
    | none => { x with unread := text.shown :: x.unread }

/-- Until the mapping gives it a place, a name is an object of its kind and no more. -/
def nameAll (kind : String) (d : Store) (rows : List Ob) : Store :=
  fold (fun (d : Store) (row : Ob) => if d.has (row.part 1) then d else d.store (row.part 1) (.ofList [kind])) d rows
/-- The types and the readings of a text, added to the relations of the metamodel, and the sentences that are neither. -/
def declared (schema : Store) (text : String) : Store × List (Ob × Ob) :=
  let taken := fun (f : Store → Ob → Option Store) (schema : Store) (ss : List Ob) =>
    let (schema, out) := fold (fun (schema, out) s => match f schema s with
      | some schema => (schema, out)
      | none => (schema, s :: out)) (schema, []) ss
    (schema, out.reverse)
  let (schema, ss) := taken declareType schema (sentences text)
  let (schema, ss) := taken declareObject schema ss
  -- what identifies a type is a value type, also where nothing else says so: 'Proposition(.Statement) is an entity type'
  let schema := fold (fun (schema : Store) (p : Ob) => if Text.isUpper p.shown && !schema.isType p then addType schema "value" p.shown else schema) schema
    (gather (fun r => (r.part 5).items) (schema.rows "Object Type" []))
  fold (fun (schema, out) s =>
    let us := units 1000 .nil (mentions schema 1000 (s.part 2).items)
    match (if (s.part 1).isNil then readingFrom us else none) with
    | some us => (declareReading schema s us, out)
    | none => (schema, (s, Ob.ofList us) :: out)) (schema, []) ss
/-- What the sentences of a text say, added to it. -/
def take' (x : Said) (text : String) : Said :=
  let (schema, ss) := declared x.schema text
  let d := nameAll "fact" (nameAll "type" x.d (schema.rows "Object Type" [])) (schema.rows "Fact Type" [])
  fold (fun x (s, us) => declareRest x s us) { x with d, schema } ss.reverse

/-- Names in turn, each behind those that it rests on, but for those that rest on it too. -/
def inTurn (rests : Ob → List Ob) : Nat → List (Bool × Ob) → Store → List Ob → List Ob
  | 0, _, _, out => out.reverse
  | _, [], _, out => out.reverse
  | k + 1, (opened, n) :: more, seen, out =>
    if opened then inTurn rests k more seen (n :: out)
    else if seen.has n then inTurn rests k more seen out else inTurn rests k (each (fun m => (false, m)) (rests n) ++ (true, n) :: more) (seen.store n "T") out
/-- What may be known of so many roles where something is asked: every way in which some of them are, and the others are not. -/
def patterns : Nat → List (List Ob)
  | 0 => [[]]
  | k + 1 => gather (fun p => ["T" :: p, .nil :: p]) (patterns k)
/-- The app in which each name that can be asked, whatever is known of its facts, stands for facts that are there. So what a name rests on is looked
through once, and not again wherever the name is read. -/
def asThere (w : World) : World :=
  let ns := each (fun n => (false, n)) (keep (fun n => !(rulesOf w n).isEmpty) w.d.names)
  fold (fun (now : World) n =>
    let vs := upTo (w.typesOf n).length
    if !n.atomic || (rulesOf w n).isEmpty || !all (fun p => (now.able [.ofList (n :: vs)] (.ofList p)).isSome) (patterns vs.length) then now
    else { now with d := now.d.store n (.ofList ["any", .ofList ["fact", n, .ofList vs, .nil, .nil, .nil]]) }) w (inTurn (restsOn w) 1000000 ns .empty [])

/-- Whether a path can be worked out from nothing: it leaves nothing open that nothing gives. -/
def works (w : World) (path : List Ob) (n : Nat) : Bool := (w.able path (blank n)).isSome
def constraintHolds (w : World) (s : Ob) : Bool :=
  let o := w.look s
  s.atomic && w.d.has s && formed o w && all (fun dn => works w (dn.part 2).items (dn.part 1).number) (asks o w)
/-- Whether an object says where facts are, of one role at least. -/
def placeGood (x : Ob) : Bool := Text.same x.kind "fact" && 0 < (x.part 3).items.length
/-- Whether what something reads is a name whose object says where its facts are or which paths give them. -/
def nameGood (w : World) (n : Ob) : Bool :=
  let o := w.look n
  n.atomic && !n.is "" && w.d.has n && (Text.same o.kind "type" || all (fun (x : Ob) => Text.same x.kind "rule" || placeGood x) (sources o))
/-- What a step asks when these places of a change are known. -/
def known' (places : Ob) : Ob := .ofList (each (fun p => if p.atomic then "T" else p.part 2) places.items)
def asksWell (w : World) (f known : Ob) : Bool := (w.able [.ofList (f :: upTo known.items.length)] known).isSome
/-- Whether all facts of a name can be asked for, and each by itself. -/
def asksAll (w : World) (n : Ob) : Bool := let k := (w.typesOf n).length; asksWell w n (.ofList (fill k "T")) && asksWell w n (blank k)
/-- The questions of a step that can't be worked out: of a fact of each name that is read, and of what each reader of it asks for where it changes. -/
def unasked (w there : World) (feeds checks : Store) : List Ob :=
  keep (fun n => !(nameGood w n && asksAll there n)) (feeds.names ++ checks.names)
    ++ pick (fun q => if asksWell there (q.part 1) (q.part 2) then none else some (q.part 1))
      (gather (fun (v : Ob) => each (fun a => Ob.ofList [a.part 1, known' (a.part 2)]) v.items) feeds.values)
    ++ pick (fun q => if (there.able (q.part 2).items (q.part 3)).isSome then none else some (q.part 1))
      (gather (fun (v : Ob) => each (fun a => Ob.ofList [a.part 1, (dn a).part 2, known' (a.part 3)]) v.items) checks.values)
where dn (a : Ob) : Ob := (drop ((a.part 2).number - 1) (asks (w.look (a.part 1)) w)).headD .nil

/-- The rules that nothing says the facts of, because what they give rests on itself: where they deny or count what rests on it, and where they calculate
it and no uniqueness constraint says how many there may be. -/
def circular (w : World) : List String :=
  gather (fun r =>
    let f := r.part 2
    let o := w.look f
    if !Text.same o.kind "least" then [] else
      let paths := pick (fun x => if x.part 1 == f then some (x.part 2) else none) (supplies (w.look (r.part 1)) w)
      let says := fun (yes : Bool) (why : String) =>
        if yes then each (fun c => (c.part 3).shown ++ " (" ++ f.shown ++ " follows from " ++ why ++ ")") (w.schema.rows "Constraint" [(1, r.part 1)]) else []
      let denies := fun (p : Ob) => any (fun n => member n (o.part 2).items) (gather (deniesOf w 50) (p.part 3).items)
      let calculates := fun (p : Ob) => any (fun t => t.atomic && !member t (statedIn w .empty 50 (p.part 3).items)) (p.part 2).items
      says (any denies paths) "its own absence"
        ++ says (any (fun (n, key) => n == f && key.is "new") (zip (o.part 2).items (o.part 3).items) && any calculates paths) "itself with a new value each time")
    (w.schema.rows "Rule" [])

/-- What keeps a state from being that of an app: a name that a kind of leg has, and each sentence that can't be kept. -/
def faults (d : Store) : List String :=
  let w := appOf d
  let there := asThere w
  each (fun k => "nothing else can be called " ++ k) (keep (fun k => !Text.same (w.look (.ofText k)).kind k) aboutLegs)
    ++ each (fun r => "nothing calculates " ++ (r.part 1).shown ++ " as " ++ (r.part 2).shown)
      (keep (fun r => arity (.ofList [r.part 2]) != (w.schema.rolesOf (r.part 1)).length) (w.schema.rows "Implementation" []))
    ++ each (fun r => "nothing gives all that this speaks of: " ++ (r.part 3).shown) (keep (fun r => !constraintHolds there (r.part 1)) (w.schema.rows "Constraint" []))
    ++ circular w
    ++ each (fun n => "a step can't ask of " ++ n.shown) (distinct (unasked w there (d.at' "FEEDS").asStore (d.at' "CHECKS").asStore))

/-- What the sentences of the library and those of an app say. -/
def taken (library text : String) : Said :=
  let x := take' { d := .empty, schema := .empty } library
  let schema := fold (fun (schema : Store) (r : Ob) => schema.addRow "Library" (.ofList [r.part 1])) x.schema
    (gather (fun t => x.schema.rows t []) ["Object Type", "Fact Type", "Constraint"])
  take' { x with schema } text

/-- The state of an app, with the facts that its sentences state in FILE. What a sentence says that is not read is not known, so there is no
app until it is read or taken out (AREST, Definition 4), and neither where a sentence can't be kept or the facts break one. -/
def compile (library text : String) : Outcome × Store :=
  let x := taken library text
  let d := stateOf (layout x.d x.schema)
  let o := match each ("not read: " ++ ·) x.unread.reverse ++ faults d with
    | [] => start d x.facts.reverse
    | ss => { accepted := false, file := .empty, lines := ss }
  (o, if o.accepted then d.store "FILE" (.ofStore o.file) else .empty)

end Ast
