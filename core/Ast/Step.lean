import Ast.Rmap
import Ast.Say
/-! One command is one step (AREST, Definition Command): resolve puts what is said into FILE, derive follows what that leads to,
validate applies each constraint that reads a change to the ways that the change concerns, and emit answers. The state goes on
only where no constraint that must hold is broken.

What is said is ⟨+ or -, fact type, ⟨value, …⟩⟩. What a step asks is a question ⟨name, ⟨value, …⟩⟩, with φ for a value that may be any:
which facts of that name there are now and were before. The first questions are what the rows say that the step touched, and
a difference that one finds asks the next ones, by FEEDS. -/
namespace Ast
open Sq

/-! ### FILE with a fact more, and with a fact less -/

/-- FILE, and the cells of it that were touched, each as ⟨relation, cell⟩. -/
structure Course where
  file : Store
  touched : List Ob := []

def Course.put (c : Course) (t k row : Ob) : Course :=
  { file := c.file.store t (.ofStore ((c.file.at' t).asStore.store k row)), touched := .ofList [t, k] :: c.touched }

/-- The rows that have a fact, each in its cell. -/
def rowsWith (file : Store) (o : Ob) (vs : List Ob) : List Ob :=
  keep (fun c => full (ownColumn o) (o.part 6) (c.part 3)) (rowsOf file (o.part 2) (o.part 3).items vs)
def holds (file : Store) (o : Ob) (vs : List Ob) : Bool := !(rowsWith file o vs).isEmpty

def fillRow (row : List Ob) (kv : List (Ob × Ob)) : Ob := .ofList (fold (fun row (c, v) => put c.number v row) row kv)
/-- What stands in a new row of a relation, by its columns. -/
def fresh (w : World) (t : Ob) : List (Ob × Ob) := each (fun x => (x.part 2, x.part 3)) (w.schema.rows "Default" [(1, t)])

/-- A fact completes a row of its key that has no other fact of the same type, or is a row of its own. -/
def addFact (w : World) (_table : Ob) (c : Course) (o : Ob) (vs : List Ob) : Course :=
  let r := (c.file.at' (o.part 2)).asStore
  let own := (o.part 4).items
  let kv := known (o.part 3).items vs
  let key := keep (fun (c, _) => !member c own) kv
  let kv := if (o.part 6).isNil then kv else kv ++ each (fun c => (c, o.part 6)) own
  let free := if own.isEmpty then [] else keep (fun x => !full (ownColumn o) (o.part 6) (x.part 3)) (r.restrict (each (·.1) key) (each (·.2) key))
  match free with
  | x :: _ => c.put (o.part 2) (x.part 2) (fillRow (x.part 3).items kv)
  | [] => c.put (o.part 2) (.ofNat (r.size + 1)) (fillRow [] (fresh w (o.part 2) ++ kv))

/-- A row without a fact is no row any more where no other stated fact is left in it. -/
def dropFact (w : World) (table : Ob) (c : Course) (o : Ob) (vs : List Ob) : Course :=
  let new := fresh w (o.part 2)
  fold (fun c x =>
    let row := fillRow (x.part 3).items (each (fun c => (c, (match keep (fun d => d.1 == c) new with | d :: _ => d.2 | [] => .nil))) (o.part 4).items)
    let left := any (fun e => !((e.part 2).part 5).isNil && !(e.part 1 == o.part 5) && !(factOf' (e.part 2) row).isEmpty) table.items
    c.put (o.part 2) (x.part 2) (if left then row else .nil)) c (rowsWith c.file o vs)

/-! ### Resolve -/

def change (sign : String) (f : Ob) (vs : List Ob) : Ob := .ofList [sign, f, .ofList vs]
def homeOf (w : World) (f : Ob) : Ob := home (w.look f)

/-- What is said, in FILE: first what goes and then what comes, and a row goes last and comes first. -/
def resolve (w : World) (tables : Store) (changes : List Ob) : Course :=
  let one := fun (add : Bool) (c : Course) x =>
    let o := homeOf w (x.part 2)
    let vs := (x.part 3).items
    if (x.part 1).is "+" != add || holds c.file o vs == add then c else (if add then addFact w else dropFact w) (tables.at' (o.part 2)) c o vs
  let whole := fun (x : Ob) => ((homeOf w (x.part 2)).part 4).isNil
  let own := keep (fun x => !whole x) changes
  let whole := keep whole changes
  fold (one true) (fold (one false) { file := w.file } (own ++ whole)) (whole ++ own)

/-- Each question with its answer of the one and of the other. All are asked of the one first, for a host turns a store back to what it was once
for them all. -/
def both (f g : Ob → Ob) (qs : List Ob) : List (Ob × Ob × Ob) :=
  let a := each f qs
  (fold (fun (out, as) q => ((q, as.headD .nil, g q) :: out, as.tail)) (([] : List (Ob × Ob × Ob)), a) qs).1.reverse
def rowOf (file : Store) (x : Ob) : Ob := (file.at' (x.part 1)).asStore.at' (x.part 2)
/-- What the touched rows said that they don't say now, and the other way round: ⟨name, ⟨value, …⟩⟩. -/
def toldBy (tables was now : Store) (touched : List Ob) : List Ob :=
  gather (fun (x, a, b) => gather (fun (e : Ob) =>
    let p := Ob.ofList (factOf' (e.part 2) a)
    let q := Ob.ofList (factOf' (e.part 2) b)
    if p == q then [] else each (fun vs => .ofList [e.part 1, vs]) (p.items ++ q.items)) (tables.at' (x.part 1)).items)
    (both (rowOf was) (rowOf now) (distinct touched))

/-- The stated facts that are other than was said: those that the rows gained or lost besides, and those that didn't come or go. -/
def unsaid (w now : World) (told changes : List Ob) : List Ob :=
  let there := fun (w : World) (x : Ob) => let o := homeOf w (x.part 1); if o.isNil then Ob.nil else if holds w.file o (x.part 2).items then "T" else "F"
  fewer changes
    (gather (fun (x, was, is) => if was == is then [] else [Ob.ofList [if is.is "T" then "+" else "-", x.part 1, x.part 2]]) (both (there w) (there now) told)
    ++ gather (fun x =>
      let is := holds now.file (homeOf w (x.part 2)) (x.part 3).items
      -- one that is there was said to come, and one that isn't was not
      if is == (x.part 1).is "+" then [] else [Ob.ofList [if is then "+" else .nil, x.part 2, x.part 3]]) changes)

/-! ### Derive -/

/-- What a change concerns, each with the change's values where they are named: ⟨name, values⟩ of the facts it may change. -/
def concerns (feeds x : Ob) : List Ob := each (fun a => .ofList [a.part 1, .ofList (values (a.part 2).items (x.part 3))]) feeds.items
/-- What it puts to the constraints: ⟨constraint, which of its denials, values⟩. -/
def puts (checks x : Ob) : List Ob := each (fun a => .ofList [a.part 1, a.part 2, .ofList (values (a.part 3).items (x.part 3))]) checks.items

/-- The facts that questions find before and not now, and now and not before. -/
def differ (now before : World) (qs : List Ob) : List Ob :=
  let find := fun (w : World) (q : Ob) => Ob.ofList (w.facts (q.part 1) (q.part 2).items)
  gather (fun (q, old, new) => each (fun v => change "-" (q.part 1) v.items) (fewer new.items old.items)
    ++ each (fun v => change "+" (q.part 1) v.items) (fewer old.items new.items)) (both (find before) (find now) qs)

/-- Follows the questions to what depends on their answers, all of one round together, and gives every change that there is. Nothing is
given where that has no end in so many rounds. -/
def follow (now before : World) (feeds checks : Store) : Nat → List Ob → List Ob → List Ob → Option (List Ob)
  | 0, _, _, _ => none
  | k + 1, todo, seen, done => match fewer seen (keep (fun q => feeds.has (q.part 1) || checks.has (q.part 1)) todo) with
    | [] => some done
    | qs =>
      let more := differ now before qs
      follow now before feeds checks k (gather (fun x => concerns (feeds.at' (x.part 2)) x) more) (seen ++ qs) (done ++ more)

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
      let vs := each (fun (v : Ob) => written (v.part 1)) (project [m.part 2] these)
      if (m.part 1).isNil then Text.join ", " vs else (m.part 1).shown ++ " " ++ Text.join ", " (each quoted vs)) (dn.part 4).items
    .ofList [a.part 1, Text.join ": " (keep (fun x => x != "") [one, Text.join ", " more])]) (project vars (w.ask path (a.part 3)))

/-- Every denial, to be asked of all there is. -/
def everything (w : World) : List Ob := each (fun x => Ob.ofList [x.part 1, x.part 2, blank ((x.part 3).part 1).number]) (denials w)

/-! ### Emit -/

/-- What an app is, without its population. -/
def appOf (d : Store) : World := { d := (d.at' "DEFS").asStore, schema := (d.at' "SCHEMA").asStore, file := .empty, old := .empty }
/-- The state D as a step finds it. -/
def world (d : Store) : World :=
  let file := (d.at' "FILE").asStore
  { appOf d with file, old := file }

structure Outcome where
  accepted : Bool
  lines : List String
  file : Store
  deriving Inhabited

/-- What the constraints are that something offends, each with what does. One that must hold keeps the state as it was. -/
def verdict (w : World) (was : Store) (found : List Ob) : Outcome :=
  match found with
  | [] => { accepted := true, file := w.file, lines := [] }
  | found =>
    let rows := keep (fun r => any (fun x => x.part 1 == r.part 1) found) (w.schema.rows "Constraint" [])
    let say := fun rs => distinct (each (fun r =>
      let who := keep (fun x => x.shown != "") (distinct (each (·.part 2) (keep (fun x => x.part 1 == r.part 1) found)))
      Ob.ofText ((r.part 3).shown ++ (match who with | [] => "" | who => " (" ++ Text.join "; " (each Ob.shown who) ++ ")"))) rs)
    match keep (fun r => !(r.part 2).is "obligatory") rows with
    | [] => { accepted := true, file := w.file, lines := each Ob.shown (say rows) }
    | broken => { accepted := false, file := was, lines := each Ob.shown (say broken) }

/-- Why facts of a fact type can't be stated: the rule that gives them, or what identifies a thing. -/
def givenBy (w : World) (f : Ob) : String := match w.schema.rows "Rule" [(2, f)] with
  | r :: _ => (r.part 1).shown
  | [] => match keep (fun t => 1 < (w.schema.partsOf t).length) (w.schema.rolesOf f) with
    | t :: _ => t.shown ++ " is identified by " ++ Text.join " and " (each Ob.shown (w.schema.partsOf t))
    | [] => "nothing gives " ++ f.shown
/-- A fact that comes or goes with another one, by the sentence that says what the thing is that both are of. -/
def byItself (w : World) (x : Ob) : String := match w.schema.rows "Objectifies" [(2, x.part 1)] with
  | r :: _ => (r.part 3).shown ++ " (" ++ sayValue (r.part 1) (x.part 2) ++ ")"
  | [] => (x.part 1).shown ++ " (" ++ Text.join ", " (each (fun v => quoted (written v)) (x.part 2).items) ++ ")"

/-- What a change says of facts. One that comes brings the things with it that are there by themselves. A thing that goes takes the facts of its own
row along, and one that comes is there by the facts that come with it, where it is not of an independent type. -/
def facts' (w : World) (tables : Store) (x : Ob) : List Ob :=
  let t := x.part 2
  let own := if (homeOf w t).isNil && w.schema.isType t then [] else [x]
  if (x.part 1).is "+" then pick (fun r => if (r.part 2).isNil then none else some (change "+" (r.part 1) [(x.part 3).part (r.part 3).number])) (w.schema.rows "Independent" [(2, t)]) ++ own
  else if !w.schema.isType t then own else
    let r := w.schema.root t
    let rows := rowsOf w.file r [oneOr (upTo (w.schema.width r).length)] (x.part 3).items
    distinct (gather (fun (e : Ob) => if ((e.part 2).part 5).isNil then [] else each (fun vs => change "-" (e.part 1) vs.items) (gather (fun c => factOf' (e.part 2) (c.part 3)) rows)) (tables.at' r).items ++ own)
/-- The facts that speak of a thing, some of them. -/
def speakOf (w : World) (t v : Ob) : List String :=
  take 5 (gather (fun r =>
    let f := r.part 1
    if (homeOf w f).isNil then [] else
      each (fun (vs : Ob) => sayFactOf w f vs.items) (w.facts f (each (fun i => if i == r.part 2 then v else .nil) (upTo (w.schema.rolesOf f).length)))) (w.schema.playedBy t))
/-- Why a thing can't be there by itself: what is asked of each of its type, or else that it is to fill one of the roles there are for it. -/
def needed (w : World) (t v : Ob) : List String :=
  let who := " (" ++ sayValue t v ++ ")"
  if !(w.schema.rows "Rule" [(2, t)]).isEmpty then [givenBy w t ++ who] else
    match keep (fun r => member (needs (w.look (r.part 1))) (w.schema.lineOf t)) (w.schema.rows "Constraint" []) with
    | [] =>
      let roles := pick (fun (r : Ob) => if (homeOf w (r.part 1)).isNil then none else some (Ob.ofList [r.part 1, r.part 2])) (w.schema.playedBy t)
      if roles.isEmpty then ["nothing speaks of " ++ t.shown] else each (· ++ who) (saying w [.ofList ("mandatory" :: t :: roles)])
    | rs => each (fun r => (r.part 3).shown ++ who) rs
/-- Why what is said of a thing is not so, when the facts are in FILE. -/
def unlike (now : World) (x : Ob) : List String :=
  let t := x.part 2
  let v := (x.part 3).part 1
  if !now.schema.isType t then [] else if (x.part 1).is "-" then speakOf now t v
  else if (now.facts t [v]).isEmpty then needed now t v else []

/-- What is said put into FILE, and the questions that this asks, unless what is said can't be. -/
def said (w : World) (tables : Store) (changes : List Ob) : Except (List String) (World × List Ob) :=
  let facts := gather (facts' w tables) changes
  match keep (fun x => (homeOf w (x.part 2)).isNil) facts with
  | x :: _ => .error [givenBy w (x.part 2)]
  | [] =>
    let c := resolve w tables facts
    let now := { w with file := c.file }
    let told := distinct (toldBy tables w.file c.file c.touched)
    match gather (unlike now) changes, unsaid w now told facts with
    | [], [] => .ok (now, told)
    | [], x :: _ => .error [byItself w (.ofList x.items.tail)]
    | lines, _ => .error lines

def step (d : Store) (changes : List Ob) : Outcome :=
  let w := world d
  match said w (d.at' "TABLES").asStore changes with
  | .error lines => { accepted := false, file := w.file, lines }
  | .ok (now, told) =>
    let checks := (d.at' "CHECKS").asStore
    match follow now w (d.at' "FEEDS").asStore checks 1000 told [] [] with
    | none => { accepted := false, file := w.file, lines := ["what follows from this has no end"] }
    | some done => verdict now w.file (gather (offenders now) (distinct (gather (fun x => puts (checks.at' (x.part 2)) x) done)))

/-- The first step of an app, which states what its readings state: every constraint is asked of all there is. -/
def start (d : Store) (changes : List Ob) : Outcome :=
  let w := world d
  match said w (d.at' "TABLES").asStore changes with
  | .error lines => { accepted := false, file := w.file, lines }
  | .ok (now, _) => verdict now w.file (gather (offenders now) (everything now))

end Ast
