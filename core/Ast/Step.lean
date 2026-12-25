import Ast.Rmap
/-! One command is one step (AREST, Definition Command): resolve puts what is said into FILE, derive follows what that leads to,
validate applies each constraint that reads a change to the ways that the change concerns, and emit answers. The state goes on
only where no constraint that must hold is broken.

A change is ⟨+ or -, fact type, ⟨value, …⟩⟩. -/
namespace Ast
open Sq

/-! ### FILE with a fact more, and with a fact less -/

/-- The columns of a fact with its values, and whether each of its own is there. -/
def rowsWith (file : Store) (o : Ob) (vs : List Ob) : List Ob :=
  let own := (o.part 4).part 1
  let r := (file.at' (o.part 2)).asStore
  let kv := known (o.part 3).items vs
  keep (fun k => !own.atomic || !((r.at' k).part own.number).isNil) (r.places' (each (·.1) kv) (each (·.2) kv))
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
    keep (fun k => all (fun c => ((r.at' k).part c.number).isNil) own) (r.places' (each (·.1) key) (each (·.2) key))
  match free with
  | k :: _ => file.store (o.part 2) (.ofStore (r.store k (fillRow (r.at' k).items all')))
  | [] => file.addRow (o.part 2) (fillRow [] all')

/-- What is left of a row without a fact is nothing where only the key is left. -/
def dropFact (file : Store) (o : Ob) (vs : List Ob) : Store :=
  let own := (o.part 4).items
  let keys := gather (fun c => if c.atomic then [c] else c.items) (keep (fun c => all (fun x => !member x own) (if c.atomic then [c] else c.items)) (o.part 3).items)
  fold (fun file k =>
    let r := (file.at' (o.part 2)).asStore
    let row := fillRow (r.at' k).items (each (fun c => (c, Ob.nil)) own)
    let left := keep (fun (i, x) => !x.isNil && !member (.ofNat i) keys) (numbered row.items)
    file.store (o.part 2) (.ofStore (r.store k (if own.isEmpty || left.isEmpty then .nil else row)))) file (rowsWith file o vs)

/-! ### Resolve, derive -/

structure Course where
  file : Store
  /-- the changes that are still to be followed, and those that were, the last one first -/
  todo : List Ob
  done : List Ob := []
  seen : Store := .empty
  /-- ⟨constraint, which of its denials, way⟩, each once, in the order they came up -/
  asked : Store := .empty

def change (sign : String) (f : Ob) (vs : List Ob) : Ob := .ofList [sign, f, .ofList vs]

def resolve (w : World) (changes : List Ob) : Course :=
  let one := fun (add : Bool) (c : Course) x =>
    let o := home (w.look (x.part 2))
    let vs := (x.part 3).items
    if (x.part 1).is "+" != add || holds c.file o vs == add then c
    else { c with file := (if add then addFact else dropFact) c.file o vs, todo := x :: c.todo }
  let c := fold (one true) (fold (one false) { file := w.file, todo := [] } changes) changes
  { c with todo := c.todo.reverse }

/-- What a change concerns: ⟨name, values⟩ of the facts it may change, and what it puts to the constraints. Each once. -/
def concerns (feeds checks : Store) (c : Course × List Ob) (x : Ob) : Course × List Ob :=
  let vs := x.part 3
  let (c, more) := fold (fun (c, more) a =>
    let h := a.part 1
    let q := Ob.ofList [h, .ofList (values (a.part 2).items vs)]
    let id := named q
    if c.seen.has id || !(feeds.has h || checks.has h) then (c, more) else ({ c with seen := c.seen.store id "T" }, q :: more)) c (feeds.at' (x.part 2)).items
  ({ c with asked := fold (fun s a =>
      let a := Ob.ofList [a.part 1, a.part 2, .ofList (values (a.part 3).items vs)]
      let id := named a
      if s.has id then s else s.store id a) c.asked (checks.at' (x.part 2)).items }, more)

/-- Follows the changes to what depends on them, all of one round together: first what holds now, and then what held before. What
is in the one and not in the other has changed, and is the next round. -/
def derive (now before : World) (feeds checks : Store) : Nat → Course → Course
  | 0, c => c
  | k + 1, c => match c.todo with
    | [] => c
    | todo =>
      let (c, qs) := fold (concerns feeds checks) ({ c with todo := [], done := todo.reverse ++ c.done }, []) todo
      let qs := qs.reverse
      let new := each (fun q => (q, now.facts (q.part 1) (q.part 2).items)) qs
      let both := each (fun (q, new) => (q, new, before.facts (q.part 1) (q.part 2).items)) new
      let more := gather (fun (q, new, old) =>
        each (fun v => change "-" (q.part 1) v.items) (fewer new old) ++ each (fun v => change "+" (q.part 1) v.items) (fewer old new)) both
      derive now before feeds checks k { c with todo := more }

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
      let these := match unify (blank (dn.part 1).number) vars g.items with | some e => w.ask path [e] | none => []
      (m.part 1).shown ++ " " ++ Text.join ", " (each (fun v => quoted (written (v.part 1))) (project [m.part 2] these))) (dn.part 4).items
    .ofList [a.part 1, if more.isEmpty then one else one ++ ": " ++ Text.join ", " more]) (project vars (w.ask path [a.part 3]))

/-! ### Emit -/

structure Outcome where
  accepted : Bool
  lines : List String
  file : Store
  deriving Inhabited

def step (d file : Store) (changes : List Ob) : Outcome :=
  let w : World := { d, file, old := file }
  match keep (fun x => (home (w.look (x.part 2))).isNil) changes with
  | x :: _ => { accepted := false, file, lines := [match (w.look (x.part 2)).part 2 with | s => s.shown] }
  | [] =>
    let c := resolve w changes
    let before := w
    let w := { w with file := c.file }
    let c := derive w before (d.at' "FEEDS").asStore (d.at' "CHECKS").asStore 1000 c
    let found := gather (offenders w) c.asked.values
    let said := each (fun s =>
      let who := distinct (each (·.part 2) (keep (fun x => x.part 1 == s) found))
      let must := (file.rows "Constraint" [(1, s)]).all (fun r => !(r.part 2).is "obligatory")
      (must, s.shown ++ (match keep (fun x => x.shown != "") who with | [] => "" | who => " (" ++ Text.join "; " (each Ob.shown who) ++ ")"))) (distinct (each (·.part 1) found))
    match keep (·.1) said with
    | [] => { accepted := true, file := c.file, lines := each (·.2) said }
    | broken => { accepted := false, file, lines := each (·.2) broken }

end Ast
