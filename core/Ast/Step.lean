import Ast.Rmap
/-! One command is one step (AREST, Definition Command): resolve puts what is said into FILE, derive follows what that leads to,
validate applies each constraint that reads a change to the ways that the change concerns, and emit answers. The state goes on
only where no constraint that must hold is broken.

A change is ⟨+ or -, fact type, ⟨value, …⟩⟩. -/
namespace Ast
open Sq

/-! ### FILE with a fact more, and with a fact less -/

/-- The rows that have a fact, each in its cell. -/
def rowsWith (file : Store) (o : Ob) (vs : List Ob) : List Ob :=
  let own := (o.part 4).part 1
  keep (fun c => !own.atomic || !((c.part 3).part own.number).isNil) (rowsOf file (o.part 2) (o.part 3).items vs)
def holds (file : Store) (o : Ob) (vs : List Ob) : Bool := !(rowsWith file o vs).isEmpty

def fillRow (row : List Ob) (kv : List (Ob × Ob)) : Ob := .ofList (fold (fun row (c, v) => put c.number v row) row kv)

/-- A fact completes the row that it belongs to, or is a row of its own. A column of its own that no role fills says T. -/
def addFact (file : Store) (o : Ob) (vs : List Ob) : Store :=
  let r := (file.at' (o.part 2)).asStore
  let own := (o.part 4).items
  let kv := known (o.part 3).items vs
  let key := keep (fun (c, _) => !member c own) kv
  let all' := if own.isEmpty || key.length < kv.length then kv else kv ++ each (fun c => (c, Ob.ofText "T")) own
  let free := if own.isEmpty then [] else
    keep (fun cell => all (fun c => ((cell.part 3).part c.number).isNil) own) (r.restrict (each (·.1) key) (each (·.2) key))
  match free with
  | c :: _ => file.store (o.part 2) (.ofStore (r.store (c.part 2) (fillRow (c.part 3).items all')))
  | [] => file.addRow (o.part 2) (fillRow [] all')

/-- What is left of a row without a fact is nothing where only the key is left. -/
def dropFact (file : Store) (o : Ob) (vs : List Ob) : Store :=
  let own := (o.part 4).items
  let keys := gather (fun c => if c.atomic then [c] else c.items) (keep (fun c => all (fun x => !member x own) (if c.atomic then [c] else c.items)) (o.part 3).items)
  fold (fun file c =>
    let r := (file.at' (o.part 2)).asStore
    let row := fillRow (c.part 3).items (each (fun c => (c, Ob.nil)) own)
    let left := keep (fun (i, x) => !x.isNil && !member (.ofNat i) keys) (numbered row.items)
    file.store (o.part 2) (.ofStore (r.store (c.part 2) (if left.isEmpty then .nil else row)))) file (rowsWith file o vs)

/-! ### Resolve, derive -/

structure Course where
  file : Store
  /-- the changes that are still to be followed, those that were, and what they were found to concern -/
  todo : List Ob
  done : List Ob := []
  seen : List Ob := []

def change (sign : String) (f : Ob) (vs : List Ob) : Ob := .ofList [sign, f, .ofList vs]

def resolve (w : World) (changes : List Ob) : Course :=
  let one := fun (add : Bool) (c : Course) x =>
    let o := home (w.look (x.part 2))
    let vs := (x.part 3).items
    if (x.part 1).is "+" != add || holds c.file o vs == add then c
    else { c with file := (if add then addFact else dropFact) c.file o vs, todo := x :: c.todo }
  -- a row goes when nothing is left in it but its key, and comes with its key
  let own := keep (fun (x : Ob) => !((home (w.look (x.part 2))).part 4).isNil) changes
  let whole := keep (fun (x : Ob) => ((home (w.look (x.part 2))).part 4).isNil) changes
  let c := fold (one true) (fold (one false) { file := w.file, todo := [] } (own ++ whole)) (whole ++ own)
  { c with todo := c.todo.reverse }

/-- What a change concerns, each with the change's values where they are named: ⟨name, values⟩ of the facts it may change. -/
def concerns (feeds x : Ob) : List Ob :=
  each (fun a => .ofList [a.part 1, if (a.part 2).is "id" then .ofList [x.part 3] else .ofList (values (a.part 2).items (x.part 3))]) feeds.items
/-- What it puts to the constraints: ⟨constraint, which of its denials, values⟩. -/
def puts (checks x : Ob) : List Ob := each (fun a => .ofList [a.part 1, a.part 2, .ofList (values (a.part 3).items (x.part 3))]) checks.items

/-- Follows the changes to what depends on them, all of one round together: first what holds now, and then what held before. What
is in the one and not in the other has changed, and is the next round. -/
def derive (now before : World) (feeds checks : Store) : Nat → Course → Course
  | 0, c => c
  | k + 1, c => match c.todo with
    | [] => c
    | todo =>
      let qs := fewer c.seen (keep (fun q => feeds.has (q.part 1) || checks.has (q.part 1)) (gather (fun x => concerns (feeds.at' (x.part 2)) x) todo))
      let new := each (fun q => (q, now.facts (q.part 1) (q.part 2).items)) qs
      let both := each (fun (q, new) => (q, new, before.facts (q.part 1) (q.part 2).items)) new
      let more := gather (fun (q, new, old) =>
        each (fun v => change "-" (q.part 1) v.items) (fewer new old) ++ each (fun v => change "+" (q.part 1) v.items) (fewer old new)) both
      derive now before feeds checks k { c with todo := more, done := c.done ++ todo, seen := c.seen ++ qs }

/-- The things that are facts and are spoken of without being so, each with the sentence that says what they are: one that a change
speaks of is a fact already or comes with the step, and a fact that is withdrawn has nothing left that speaks of it. -/
def unfounded (w : World) (c : Course) (changes : List Ob) : List Ob :=
  let comes := fun (f v : Ob) => member (.ofList ["+", f, v]) changes
  let tell := fun (r v : Ob) => Ob.ofList [r.part 3, (r.part 1).shown ++ " " ++ quoted (written v)]
  gather (fun x =>
    if (x.part 1).is "+" then gather (fun (t, v) => gather (fun r =>
        if comes (r.part 2) v || holds w.file (home (w.look (r.part 2))) v.items then [] else [tell r v]) (w.schema.rows "Objectifies" [(1, t)]))
      (zip (w.schema.rolesOf (x.part 2)) (x.part 3).items)
    else gather (fun r => if comes (x.part 2) (x.part 3) || !holds c.file (home (w.look (x.part 2))) (x.part 3).items then [] else [tell r (x.part 3)])
      (w.schema.rows "Objectifies" [(2, x.part 2)])) c.todo

/-! ### Validate -/

def sayValue (type v : Ob) : String := type.shown ++ " " ++ quoted (written v)

/-- What offends, as the constraint tells it: ⟨the constraint, what offends⟩. Of what there is too much, all is told. -/
def offenders (w : World) (a : Ob) : List Ob :=
  let dn := (drop ((a.part 2).number - 1) (asks (w.look (a.part 1)) w)).headD .nil
  let path := (dn.part 2).items
  let keys := (dn.part 3).items
  let vars := each (·.part 2) keys
  each (fun g =>
    let one := Text.join ", " (gather (fun (k, v) => if v.isNil then [] else [sayValue (k.part 1) v]) (zip keys g.items))
    let more := each (fun m =>
      let these := match unify (some (blank (dn.part 1).number)) vars g.items with | some e => w.ask path e | none => []
      (m.part 1).shown ++ " " ++ Text.join ", " (each (fun v => quoted (written (v.part 1))) (project [m.part 2] these))) (dn.part 4).items
    .ofList [a.part 1, if more.isEmpty then one else one ++ ": " ++ Text.join ", " more]) (project vars (w.ask path (a.part 3)))

/-! ### Emit -/

/-- The state D as a step finds it. -/
def world (d : Store) : World :=
  let file := (d.at' "FILE").asStore
  { d := (d.at' "DEFS").asStore, schema := (d.at' "SCHEMA").asStore, file, old := file }

structure Outcome where
  accepted : Bool
  lines : List String
  file : Store
  deriving Inhabited

def step (d : Store) (changes : List Ob) : Outcome :=
  let w := world d
  let file := w.file
  match keep (fun x => (home (w.look (x.part 2))).isNil) changes with
  | x :: _ => { accepted := false, file, lines := [match (w.look (x.part 2)).part 2 with | s => s.shown] }
  | [] =>
    let c := resolve w changes
    match unfounded w c changes with
    | x :: _ => { accepted := false, file, lines := [(x.part 1).shown ++ " (" ++ (x.part 2).shown ++ ")"] }
    | [] =>
    let before := w
    let w := { w with file := c.file }
    let checks := (d.at' "CHECKS").asStore
    let c := derive w before (d.at' "FEEDS").asStore checks 1000 c
    let found := gather (offenders w) (distinct (gather (fun x => puts (checks.at' (x.part 2)) x) c.done))
    let said := each (fun s =>
      let who := distinct (each (·.part 2) (keep (fun x => x.part 1 == s) found))
      let row := (w.schema.rows "Constraint" [(1, s)]).headD .nil
      (!(row.part 2).is "obligatory", (row.part 3).shown ++ (match keep (fun x => x.shown != "") who with | [] => "" | who => " (" ++ Text.join "; " (each Ob.shown who) ++ ")"))) (distinct (each (·.part 1) found))
    match keep (·.1) said with
    | [] => { accepted := true, file := c.file, lines := each (·.2) said }
    | broken => { accepted := false, file, lines := each (·.2) broken }

end Ast
