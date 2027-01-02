import LambdaHost.Core.Crud
import LambdaHost.Core.Ask

/-! ABDUCTION: THE EVENTS AN OBSERVATION FOLLOWS FROM.

An observation is what follows from events that are consistent. explain [facts] takes what was observed and works back
through the rules to the events it can follow from: a rule that concludes the fact is read with the observed values
bound, every fact its other legs read is found in the store, and the leg the store lacks is supposed. A supposed fact of
a fact type that is entered is an event; one of a fact type some rule derives is worked back in its turn. A player that
nothing binds ranges over its object type's population, so an event is a point in the paper's candidate fact space, and
the readings say only the domain: its fact types, rules, constraints and facts.

Each point is then judged as a write is (app:suppose), over the population less the observed facts, so that no
observation follows from itself, and nothing is stored. The events are consistent with that population where no alethic
constraint refuses them, and an observation follows from them where the model they leave holds it. So what explain
answers is Explain's explainsF of the app: working back only chooses the points judged. That working back leaves out no
event an observation can follow from is Explain.follows_iff_backward.

Two bounds keep the points few. An event is supposed only where what the constraints require of it is already so: the
consequent of a subset constraint whose antecedent is that one fact, joined to the statement, and each uniqueness over
the event's fact type. And an explanation supposes one event, or two for an observation that no one event explains
(most): a way back that lacks more is given up where it does, so a recursive rule adds none. So events are not found
where one needs another before the constraints allow it, nor where it takes three; judging such events by name still
answers. The cost is one statement for each rule and set of lacking legs on the way back, each through the indexes of
the bound roles, and one judged write for each point; the ways back stand for at most the pairs of facts reached. -/
namespace Core.Serve.Abduction
open Verbalization (Words)

/-- The most events one explanation supposes, and so the most facts a way back may lack. -/
def most : Nat := 2

/-- The most rules worked back through, one after another. -/
def depth : Nat := 64

/-- A rule read back from the fact it concludes: the statement whose parameters are that fact's values, and whose rows
are the facts the rule lacks, each the fact type's name and a value for each role; and each lacking fact's columns. -/
structure Step where
  head : String
  lack : List String
  sql : String
  parts : List (List Nat)

private def text (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

/-- A fact type read under an alias: its table, each role's column and the test that the row holds the fact. -/
private structure Row where
  source : String
  cols : List String
  tests : List String

private def rowOf (p : Sql.Projection) (a : String) : Row :=
  ⟨s!"{p.table} AS {a}", p.columns.map (s!"{a}." ++ ·), p.group.toList.map fun (_, c) => s!"{a}.{c} IS NOT NULL"⟩

/-- The statement of the values that a player has: those in the roles it plays and those its value constraint lists. -/
private def valuesOf (placed : Std.HashMap String Sql.Projection) (listed : Std.HashMap String (List Fact)) (n : Words)
    (played : List (Words × String × Nat)) : Option String :=
  let reads := played.filterMap fun (_, k, i) => do
    let r := rowOf (← placed[k]?) "v"
    return s!"SELECT {← r.cols[i]?} AS v FROM {r.source}" ++
      (if r.tests.isEmpty then "" else " WHERE " ++ " AND ".intercalate r.tests)
  let said := (listed.getD (Core.valKey n) []).filterMap fun f => f.2.head?.map (s!"SELECT {text ·} AS v")
  let all := reads ++ said
  if all.isEmpty then none else some (Sql.compound " UNION " all)

/-- What the statements are written over: the map, the fact types with their players, the app and what each fact type's
change reaches. -/
structure Over where
  m : Bootstrap.Mapping
  fts : NavPolicy.Types
  A : App
  impact : List (String × List String)
  -- what each statement asks, held here so that it is gathered once: the types whose instances are filed, each fact
  -- type's players and its place in the map, the values that each other type has, the keys of each fact type, and what its
  -- change reaches
  filed : Std.HashSet String := .ofList (A.fl.flatMap fun (_, rs) => rs.flatMap (·.2))
  players : Std.HashMap String (List Words) := byFirst fts
  placed : Std.HashMap String Sql.Projection := byFirst (fts.filterMap fun (k, ns) =>
    (Sql.projectionIn m.top m.own m.group k ns).map (k, ·))
  values : Std.HashMap Words String :=
    let played := byKey Prod.fst (fts.flatMap fun (k, ns) => ns.zipIdx.map fun (n, i) => (n, k, i))
    let listed := byKey Prod.fst A.S.lits
    .ofList ((eraseDupsH (fts.flatMap Prod.snd)).filterMap fun n =>
      if filed.contains (" ".intercalate n) then none else (valuesOf placed listed n (played.getD n [])).map (n, ·))
  keys : Std.HashMap String (List (String × List Nat)) := byKey Prod.fst A.S.ucs
  reached : Std.HashMap String (List String) := byFirst impact

private def Over.row (o : Over) (a k : String) : Option Row := (o.placed[k]?).map (rowOf · a)

private abbrev Env := List (Nat × String)

/-- Arguments against columns: a variable bound before must agree, an unbound one is bound to its column. -/
private def bindArgs (env : Env) (tests : List String) : List Join.Arg → List String → Env × List String
  | .var v :: as, c :: cs =>
    match env.lookup v with
    | some e => bindArgs env (tests ++ [s!"{c} = {e}"]) as cs
    | none => bindArgs ((v, c) :: env) tests as cs
  | .val t :: as, c :: cs => bindArgs env (tests ++ [s!"{c} = {text t}"]) as cs
  | _, _ => (env, tests)

private def valueOf (env : Env) : Join.Arg → Option String
  | .var v => env.lookup v
  | .val t => some (text t)

/-- No row of the fact type agrees with these values, a value left open agreeing with any. -/
private def Over.lacks (o : Over) (k : String) (vs : List (Option String)) : Option String := do
  let r ← o.row "n" k
  let tests := r.tests ++ (r.cols.zip vs).filterMap fun (c, v) => v.map (s!"{c} = " ++ ·)
  return s!"NOT EXISTS (SELECT 1 FROM {r.source}" ++
    (if tests.isEmpty then "" else " WHERE " ++ " AND ".intercalate tests) ++ ")"

/-- The population a player ranges over: of a type whose instances are filed, those instances; of a value type, the
values in the roles it plays and the ones its value constraint lists. -/
private def Over.extent (o : Over) (a : String) (n : Words) : Option (String × String × List String) := do
  let name := " ".intercalate n
  if o.filed.contains name then
    let r ← o.row a o.A.ik
    return (r.source, ← r.cols[0]?, r.tests ++ [s!"{← r.cols[1]?} = {text name}"])
  return (s!"({← o.values[n]?}) AS {a}", s!"{a}.v", [])

/-- What the subset constraints whose antecedent is this one fact require of it: the consequent's legs, over the leg's
own arguments, a variable of the constraint's own numbered from fresh. -/
private def Over.requires (o : Over) (l : Join.Leg) (fresh : Nat) : List (List Join.Leg) :=
  o.A.S.subs.filterMap fun (a, c) => do
    let [la] := a.legs | Option.none
    guard (la.ft == l.ft && !la.neg && a.cmps.isEmpty && c.cmps.isEmpty && la.args.length == l.args.length)
    let rest := c.legs.erase la
    guard (rest.length + 1 == c.legs.length && rest.all (!·.neg))
    let pairs := la.args.zip l.args
    guard (pairs.all fun (p, q) => match p with | .val _ => p == q | .var _ => pairs.all fun (p', q') => p != p' || q == q')
    return rest.map fun r => { r with args := r.args.map fun
      | .var v => (pairs.lookup (Join.Arg.var v)).getD (.var (fresh + v))
      | .val t => .val t }

/-- A rule read back with the said legs at these places lacking. A leg the store holds is joined; what the constraints
require of a lacking fact is joined too, but for a fact type that supposing it could itself supply; a player nothing
binds ranges over its population; and a lacking fact is one the store does not hold, whose keys no other fact of its
fact type holds. A denied leg holds no fact. A comparison is left to the judge. -/
def Over.step (o : Over) (r : Join.JRule) (at_ : List Nat) : Option Step := do
  let said := r.legs.filter (!·.neg)
  let lack ← at_.mapM fun i => said[i]?
  let params := (List.range r.out.length).map Sql.param
  let mut (env, tests) := bindArgs [] (params.map (· ++ " IS NOT NULL")) r.out params
  let mut sources : List String := []
  let changed := lack.flatMap fun l => l.ft :: o.reached.getD l.ft []
  let needs := lack.zipIdx.flatMap fun (l, i) => (o.requires l (1000 * (i + 1))).filter fun legs =>
    legs.all fun q => !changed.contains q.ft && o.players.contains q.ft
  let held := (said.zipIdx.filter fun p => !at_.contains p.2).map Prod.fst ++ needs.flatten
  for (l, i) in held.zipIdx do
    let row ← o.row s!"h{i}" l.ft
    sources := sources ++ [row.source]
    (env, tests) := bindArgs env (tests ++ row.tests) l.args row.cols
  for l in lack do
    let ns ← o.players[l.ft]?
    guard (ns.length == l.args.length)
    for (a, n) in l.args.zip ns do
      if let .var v := a then
        if (env.lookup v).isNone then
          let (source, col, more) ← o.extent s!"x{v}" n
          sources := sources ++ [source]
          tests := tests ++ more
          env := (v, col) :: env
  for l in lack do
    let vs := l.args.map (valueOf env)
    tests := tests ++ [← o.lacks l.ft vs]
    for (_, span) in o.keys.getD l.ft [] do
      if span.length < l.args.length then
        tests := tests ++ [← o.lacks l.ft (vs.zipIdx.map fun (v, i) => if span.contains i then v else Option.none)]
  for l in r.legs do
    if l.neg then tests := tests ++ [← o.lacks l.ft (l.args.map (valueOf env))]
  let mut cols : List String := []
  let mut parts : List (List Nat) := []
  for l in lack do
    let vs ← l.args.mapM (valueOf env)
    parts := parts ++ [(List.range (vs.length + 1)).map (cols.length + 1 + ·)]
    cols := cols ++ text l.ft :: vs
  guard (cols.length ≤ Ask.K)
  let sql := s!"SELECT DISTINCT {Sql.commas cols}" ++
    (if sources.isEmpty then "" else " FROM " ++ Sql.commas sources) ++
    (if tests.isEmpty then "" else " WHERE " ++ " AND ".intercalate tests.eraseDups)
  return ⟨r.head, lack.map (·.ft), sql, parts⟩

/-- The places of up to n of k legs, one at least. -/
def places (k : Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => if n == 0 then (List.range k).map ([·]) else
      places k n ++ ((places k n).filter (·.length == n)).flatMap fun s =>
        (List.range k).filterMap fun i => if s.all (i < ·) then some (i :: s) else none

/-- The rules read back, each with its places, that can end in events: every fact it lacks is of a fact type that is
entered as ordinary input (Crud.eligibleIn) or of one such a rule concludes. -/
def Over.plans (o : Over) : List (Join.JRule × List Nat) := Id.run do
  let names := Crud.withheld o.A
  let enters := Crud.eligibleIn names o.A
  let mut open_ : List (Join.JRule × List Nat × List String) := o.A.S.rules.flatMap fun r =>
    let said := r.legs.filter (!·.neg)
    (places said.length most).filterMap fun s => do
      let fs := s.filterMap fun i => said[i]?.map (·.ft)
      return (r, s, fs.filter (!enters ·))
  let mut ends : Std.HashSet String := {}
  let mut out : Array (Join.JRule × List Nat) := #[]
  for _ in List.range (o.A.S.rules.length + 1) do
    let (now, later) := open_.partition fun (_, _, fs) => fs.all ends.contains
    if now.isEmpty then break
    for (r, s, _) in now do
      ends := ends.insert r.head
      out := out.push (r, s)
    open_ := later
  return out.toList

/-- The steps back of some of the plans. -/
def Over.steps (o : Over) (plans : List (Join.JRule × List Nat)) : List Step := plans.filterMap fun (r, s) => o.step r s

/-- The steps back, each found by the fact type it explains. -/
def index (steps : List Step) : Obj :=
  (keyedP (.q [.n 1, .q (steps.map fun s =>
    .q [.a s.head, .a s.sql, .q (s.parts.map fun p => .q (p.map .n))])])).getD (.q [])

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def of (i : Nat) (f : Form) := Form.comp (.sel i) f
private def tag (s : String) := Form.const (.a s)
private def none_ := Form.const (.q [])
private def keep (p xs : Form) := Form.comp (.filter p) xs
private def each (f xs : Form) := Form.comp (.alpha f) xs
private def cat := bin "concat"
private def minus (x y : Form) := Form.comp diffF (.pair x y)
private def nil := op "null"
private def neg := op "not"

/-- The steps back are looked up by name, so that they stand once in a program however often a verb asks for them: all
of them, and those that lack one fact alone. -/
def allBack := "app:stepsBack"
def oneBack := "app:oneStepBack"

/-- What is written under each name: over a fact type, the steps back from its facts. -/
def written : List (String × (List Step → Form)) :=
  [(allBack, (·)), (oneBack, List.filter (·.lack.length == 1))].map fun (name, those) =>
    (name, fun steps => bin "theta:at_key" (.prim "id") (.const (index (those steps))))

/-- Over a fact: whether some rule worked back concludes it, so it is no event. -/
private def concluded : Form := neg (nil (op allBack (.sel 1)))

/-- Whether a list holds at most n. -/
private def upTo (xs : Form) : Nat → Form
  | 0 => nil xs
  | n + 1 => .cond (nil xs) (.const T) (upTo (op "tl" xs) n)

/-- ⟨database, ⟨facts to explain, events supposed⟩⟩ to what each way back leaves: the first fact to explain put aside
for the facts a rule that concludes it lacks, those a rule concludes to explain in turn and the rest events. A way
that lacks more facts than an explanation may suppose is given up. -/
def backF (back : String) : Form :=
  -- ⟨database, the fact, the other facts to explain, the events⟩
  let ctx := listF [.sel 1, of 1 (of 1 (.sel 2)), op "tl" (of 1 (.sel 2)), of 2 (.sel 2)]
  -- over ⟨ctx, step⟩
  let rows := op "sqlite:query" (listF [of 1 (.sel 1), of 2 (.sel 2), op "tl" (of 2 (.sel 1))])
  -- over ⟨⟨ctx, columns⟩, row⟩, then ⟨ctx, facts⟩
  let facts := each Ask.pickF (bin "distr" (of 2 (.sel 1)) (.sel 2))
  let left := listF [op "dedup" (cat (of 3 (.sel 1)) (keep concluded (.sel 2))),
    op "dedup" (cat (of 4 (.sel 1)) (keep (neg concluded) (.sel 2)))]
  let ways := keep (upTo (cat (.sel 1) (.sel 2)) most)
    (each (.comp left (.pair (of 1 (.sel 1)) facts)) (bin "distl" (.pair (.sel 1) (of 3 (.sel 2))) rows))
  .comp (op "concat" (each ways (bin "distl" (.prim "id") (op back (of 1 (.sel 2)))))) ctx

/-- ⟨database, facts⟩ to the sets of events any of the facts can follow from, each way back followed once. -/
def pointsF (back : String) : Form :=
  let start := each (listF [listF [.prim "id"], none_]) (.sel 2)
  let next := minus (op "dedup" (op "concat" (each (backF back) (bin "distl" (.sel 1) (.sel 2))))) (.sel 3)
  let go := Form.comp (listF [.sel 1, keep (neg (nil (.sel 1))) (.sel 4), cat (.sel 3) (.sel 4)])
    (listF [.sel 1, .sel 2, .sel 3, next])
  op "dedup" (each (.sel 2) (keep (nil (.sel 1)) (of 3
    (.comp (.iter depth (.cond (nil (.sel 2)) (.prim "id") go)) (listF [.sel 1, start, start])))))

/-- ⟨⟨database, observed facts, those the store holds⟩, events⟩ to the point judged: ⟨events, whether they are
consistent, the observed facts that follow, what else follows, the inferences those observed facts rest on, the
obligations they break, each with its violations⟩, or the violations of what refuses them in the fourth place. An inference is ⟨facts, a rule's sentence, the fact the rule concludes from them⟩, all
three asserted in the model the events leave (Change.whysF): "p, therefore q". The events are
supposed of the store less the observed facts that can be entered (P); one that only follows is not there to be taken
away. An observed fact follows where the change puts it, or where the store holds it and the change does not take it. -/
def judgeF (P : List (String × Nat)) : Form :=
  let verdict := op "app:suppose" (listF [of 1 (.sel 1), .sel 2, keep (neg (unfitTF P)) (of 2 (.sel 1))])
  -- over ⟨the pair, the verdict⟩
  let ctx := of 1 (.sel 1)
  let events := of 2 (.sel 1)
  let puts := of 2 (.sel 2)
  let drops := of 3 (.sel 2)
  let holds := bin "or" (bin "member" (.sel 1) (of 1 (.sel 2)))
    (bin "and" (bin "member" (.sel 1) (of 2 (.sel 2))) (neg (bin "member" (.sel 1) (of 3 (.sel 2)))))
  let follow := each (.sel 1) (keep holds (bin "distr" (of 2 ctx) (listF [puts, of 3 ctx, drops])))
  let consistent := bin "eq" (of 1 (.sel 2)) (tag "committed")
  -- the inferences are read from the model the events leave: the store, less what the change takes, with what it puts
  let inferred := op "change:why" (.pair follow (Change.stateF (of 1 ctx) drops puts))
  .comp (.cond consistent (listF [events, .const T, follow, minus (minus puts events) (of 2 ctx), inferred, of 6 (.sel 2)])
    (listF [events, .const F, none_, of 2 (.sel 2), none_, none_])) (.pair (.prim "id") verdict)

/-- explain [observed facts] answers each set of events the observed facts follow from, as ⟨"explains", the events, the
observed facts that follow, what else follows, the inferences those facts rest on, the obligations the events break, each
with its violations⟩, those from which every observed fact follows first, and then ⟨"nothing explains", the rest⟩. explain [observed facts, events] judges those events alone, and answers ⟨"is inconsistent", the
events, the violations⟩ where a constraint refuses them. An observed fact is of any fact type, an event of one that is
entered. Nothing is stored. -/
def explainF (A : App) : Form :=
  let judge := judgeF A.P
  let given := argF 1
  let probes := each (.pair (.pair (.sel 1) (.const (.n 1))) (.sel 2)) (.sel 2)
  let held := keep (bin "member" (.sel 1) (.sel 2)) (bin "distr" (.sel 2) (op "app:roles" (.pair (.sel 1) probes)))
  -- ⟨database, observed facts, those the store holds⟩
  let ctx := Form.comp (listF [.sel 1, .sel 2, each (.sel 1) held]) (.pair dbF (op "dedup" given))
  let explains := listF [tag "explains", .sel 1, .sel 3, .sel 4, .sel 5, .sel 6]
  let said := Form.cond (.sel 2) explains (listF [tag "is inconsistent", .sel 1, .sel 4])
  -- over ⟨ctx, what follows with nothing supposed, what is left to explain⟩
  let judged (back : String) := keep (.cond (.sel 2) (neg (nil (.sel 3))) (.const F))
    (each (.comp (listF [.sel 1, .sel 2, minus (.sel 3) (of 2 (.sel 5)), .sel 4, .sel 6, .sel 7])
        (listF [of 1 (.sel 1), of 2 (.sel 1), of 3 (.sel 1), of 4 (.sel 1), .sel 2, of 5 (.sel 1), of 6 (.sel 1)]))
      (bin "distr" (each judge (bin "distl" (.sel 1) (.comp (pointsF back) (.pair (of 1 (.sel 1)) (.sel 3)))))
        (.prim "id")))
  let explained (points : Form) := op "concat" (each (.sel 3) points)
  -- What one event explains is not asked again. The rest is asked with up to the most an explanation supposes.
  let found := Form.comp (.cond (nil (.sel 3)) (.sel 2)
      (op "dedup" (cat (.sel 2) (.comp (judged allBack) (listF [of 1 (.sel 1), of 2 (.sel 1), .sel 3])))))
    (.comp (listF [.sel 1, .sel 2, minus (of 3 (.sel 1)) (explained (.sel 2))]) (.pair (.prim "id") (judged oneBack)))
  -- over ⟨that, the points that explain⟩
  let rest := of 3 (.sel 1)
  let whole := nil (minus (.sel 2) (of 3 (.sel 1)))
  let ranked := cat (each (.sel 1) (keep whole (bin "distr" (.sel 2) rest)))
    (each (.sel 1) (keep (neg whole) (bin "distr" (.sel 2) rest)))
  let left := minus rest (explained (.sel 2))
  let already := of 2 (.sel 1)
  let answer := op "concat" (listF [
    .cond (nil already) none_ (listF [listF [tag "explains", none_, already, none_, of 4 (.sel 1), none_]]),
    each explains ranked, .cond (nil left) none_ (listF [listF [tag "nothing explains", left]])])
  let search := Form.comp answer (.comp (.pair (.prim "id") found)
    (.comp (listF [.sel 1, of 3 (.sel 2), minus (of 2 (.sel 1)) (of 3 (.sel 2)), of 5 (.sel 2)])
      (.pair (.prim "id") (.comp judge (.pair (.prim "id") none_)))))
  let alone := listF [.comp said (.comp judge (.pair ctx (argF 2)))]
  let known := A.fts.map fun (k, ns) => (k, ns.length)
  -- a value is one thing: a fact given with a sequence where a value belongs fits no fact type
  let listed := bin "member" (.const F) (each (.prim "atom") (op "tl" (.prim "id")))
  let unfit := cat (keep (bin "or" (unfitTF known) listed) given)
    (keep (bin "or" (unfitTF A.P) listed) (op "concat" (op "tl" (.sel 3))))
  .cond (nil unfit) (.cond (nil (op "tl" (.sel 3))) (.comp search ctx) alone)
    (listF [listF [tag "fits no fact type", unfit]])

end Core.Serve.Abduction
