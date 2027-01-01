import LambdaHost.Core.Bootstrap
import LambdaHost.Core.KernelPredicate
import LambdaHost.Core.KernelMotion
import LambdaHost.Mu

/-!
Translate the executable join rules recovered from declaration rows into
the data language read by k:boot. Each head is installed with all its rules
and all derived inputs, or with a diagnostic explaining why it was excluded.
The carrier contains no precomputed answers and dispatch still goes through
the shipped k:rho. The comparison is on sets of tuples (well-shaped text
rows), not the order of witnesses or their intermediate multiplicities.
-/
namespace Core.KernelRecipes
open Join

/-- A number identifies a role variable. A singleton quotes a lexical
value, including a numeral. No executable code is accepted from a row. -/
private def argument : Arg → V
  | .var i => .n (i+1 : Nat)
  | .val s => .q #[.s s]

private def arguments (args : List Arg) := V.q (args.toArray.map argument)

/-- The kernel orders values. Equal is at most and at least, and not equal is no one restriction of a recipe. -/
private def comparisons (c : Comp) : Except String (List V) :=
  let said := fun (op : String) => V.q #[.s op,argument c.a,argument c.b]
  match c.op with
  | .lt => .ok [said "lt"]
  | .le => .ok [said "le"]
  | .gt => .ok [said "gt"]
  | .ge => .ok [said "ge"]
  | .eq => .ok [said "le", said "ge"]
  | .ne | .same | .other | .typed | .untyped =>
    .error "a recipe holds no comparison that says not equal, none of two things, and none with a data type"

/-- Encode the recovered rule without choosing any joins, tests or output
positions. The same compiler handles an ordinary head and a count. -/
def clause (r : JRule) (ground : Option String) (fold : V) :
    Except String V := do
  let alias := r.head ++ "#base"
  if r.legs.any (fun l => l.ft == alias || l.args.contains (.val alias)) || r.out.contains (.val alias) ||
      r.cmps.any (fun c => c.a == .val alias || c.b == .val alias) then
    throw "collision with the kernel's recursive head alias"
  let legs := r.legs.toArray.map fun l => V.q #[.s l.ft, arguments l.args, Mu.tv l.neg]
  let cmps ← r.cmps.mapM comparisons
  return .q #[.q legs, arguments r.out, .q cmps.flatten.toArray,
    (ground.map V.s).getD (.q #[]), fold]

private def compile (defs : Mu.Defs) (r : JRule) (ground : Option String) (fold : V) :
    Except String V := do
  let result ← Mu.evPure defs givenFuel (.s "k:compile_recipe") (← clause r ground fold)
  let .q #[.s "proj",_,_] := result |
    throw s!"cannot compile {r.head} with the given sources, bindings and aggregate"
  return result

def compileRecipe (defs : Mu.Defs) (r : JRule) (ground : Option String := none) : Except String V :=
  compile defs r ground (.q #[])

/-- What an aggregate folds, as the recipe compiler reads it; it has no recipe for a greatest, a least or a calculated
value. -/
def foldData (a : Agg.ARule) : Except String V := do
  let op ← match a.op with
    | .sum => pure "sum"
    | .count => pure "count"
    | .max | .min | .avg => throw s!"{a.head} takes a group's greatest, least or average, and the recipe compiler folds counts and sums alone"
    | .calc _ => throw s!"{a.head}'s value is calculated, and the recipe compiler folds counts and sums alone"
  return .q #[.s op, .n a.nkey, .n a.pos]

def compileAggregate (defs : Mu.Defs) (a : Agg.ARule) : Except String V := do
  compile defs a.jr none (← foldData a)

structure Group where
  head : String
  mode : String
  clauses : List V
  inputs : List String

private def literalSource (m : Bootstrap.Model) (r : JRule) : String :=
  if m.implications.any (·.rule == r) then Bootstrap.lexical else Bootstrap.constantValue

private def groupOf (m : Bootstrap.Model) (s : CSchema) (head mode : String)
    (reserved : List String) : Except String Group := do
  if reserved.contains head && !Core.stepHeads.contains head then throw "unknown step producer"
  let rules := s.rules.filter (·.head == head)
  let folds := s.aggs.filter (·.head == head)
  if Core.foldHeads.contains head then
    unless rules.isEmpty && folds.isEmpty do throw "ambiguous transition history"
    return ⟨head,mode,[],[]⟩
  if rules.isEmpty && folds.isEmpty then throw "no join rules"
  let legs := (rules ++ folds.map (·.jr)).flatMap (·.legs)
  if !folds.isEmpty && legs.any (·.ft == head) then throw "aggregate on a recursive head"
  if legs.any (fun l => l.ft == head && l.neg) then throw "negative recursion"
  let recursive := legs.any (·.ft == head)
  let inputs := (legs.map (·.ft)).eraseDups.filter (· != head)
  if inputs.any (fun ft => (s.lits.lookup ft).isSome) then throw "literal relation requires a separate carrier"
  let kind := match mode with
    | "fully-derived" => "full"
    | "semi-derived" => "semi"
    | m => m
  let clauses := (← rules.mapM fun r => clause r (if recursive then some (literalSource m r) else none) (.q #[])) ++
    (← folds.mapM fun a => do clause a.jr none (← foldData a))
  return ⟨head, kind, clauses, inputs⟩

structure Plan where
  groups : List Group
  unavailable : List (String × String) := []
  motion : Option KernelMotion.Context := none
  literals : List (String × String × String) := []

def Plan.heads (plan : Plan) := plan.groups.map (·.head)

def Plan.recipes (plan : Plan) : List Group :=
  plan.groups.filter fun g => !plan.motion.any (·.owns g.head)

/-- Group the supplied rows without inventing declarations or players. -/
def descriptors (p : List Fact) (slots : List String := []) : V := Id.run do
  let mut rows : Std.HashMap String (Array V) := {}
  for k in slots do rows := rows.insert k #[]
  for (ft,vs) in p do
    rows := rows.insert ft ((rows.getD ft #[]).push (.q (vs.toArray.map V.s)))
  let empty := V.q #[]
  let fts := rows.toList.map fun (ft,vs) => V.q #[.s ft,empty,empty,empty,.q vs]
  return .q fts.toArray

/-- The admitted instruction contains the population, modes, rule syntax
and a motion plan. No host-compiled recipes or derived answers are sent. -/
def Plan.program (plan : Plan) (p : List Fact) : Except String V := do
  for (_,src,literal) in plan.literals do
    unless p.any (fun (k,vs) => k == src && vs[1]? == some literal) do
      throw s!"missing lexical value of a recursive path {literal}"
  let (base,motion) ← match plan.motion with
    | none => pure (p,V.q #[])
    | some ctx =>
      let seeds := plan.groups.filterMap fun g =>
        if ctx.reserved.contains g.head then some (g.head,g.clauses) else none
      ctx.prepare seeds plan.heads p
  let modes := plan.groups.toArray.map fun g => V.q #[.s g.head,.s g.mode]
  let groups := plan.recipes.toArray.map fun g => V.q #[.s g.head,.q g.clauses.toArray]
  return .q #[descriptors base (plan.heads.filter fun k => plan.motion.any (·.owns k)),
    .q modes,.q groups,motion]

def Plan.boot (plan : Plan) (defs : Mu.Defs) (p : List Fact) : Except String V := do
  let result ← Mu.evPure defs givenFuel (.s "k:boot_model") (← plan.program p)
  let .q _ := result | throw "kernel refused a rule, mode or machine dependency"
  return result

/-- Install a group only after its derived inputs. A self-reference is
handled by k:rp_fix. A cycle across distinct heads stays uninstalled. -/
def available (m : Bootstrap.Model) (s : CSchema) (reserved : List String) : Plan := Id.run do
  let mut pending := []
  let mut unavailable := []
  for (head,mode) in m.modes do
    match groupOf m s head mode reserved with
    | .error why => unavailable := (head,why) :: unavailable
    | .ok g => pending := g :: pending
  let mut done : List Group := []
  for _ in [:pending.length] do
    let ready (g : Group) := g.inputs.all fun f =>
      (m.modes.lookup f).isNone || done.any (·.head == f)
    let (next,wait) := pending.partition ready
    if next.isEmpty then break
    done := next ++ done
    pending := wait
  for g in pending do
    let absent := g.inputs.filter fun f => (m.modes.lookup f).isSome && !done.any (·.head == f)
    unavailable := (g.head,"unavailable or cyclic inputs " ++ ", ".intercalate absent) :: unavailable
  let groups := done.reverse
  let literals := groups.flatMap fun g =>
    let rules := s.rules.filter (·.head == g.head)
    if rules.any (fun r => r.legs.any (·.ft == g.head)) then
      rules.flatMap fun r => r.out.filterMap fun a => match a with
        | .val v => some (g.head,literalSource m r,v)
        | _ => none
    else []
  let motion := if groups.any (fun g => reserved.contains g.head || Core.foldHeads.contains g.head)
    then some (KernelMotion.context m s reserved) else none
  return ⟨groups,unavailable.reverse,motion,literals.eraseDups⟩

/-- Select an ordinary dependency closure without executing unrelated
machines. A guard on a transition may name any declared relation. -/
def Plan.select (plan : Plan) (targets : List String) : Except String Plan := do
  for h in targets do
    unless plan.heads.contains h do throw s!"{h} — {(plan.unavailable.lookup h).getD "not a derived head"}"
  let mut need := targets
  let mut groups := []
  for g in plan.groups.reverse do
    if need.contains g.head then
      groups := g :: groups
      need := g.inputs ++ need
  -- A live guard can reference any derived relation. Its dependencies
  -- are only known once the population has been supplied.
  if need.contains Bootstrap.instances || groups.any (fun g => plan.motion.any (·.owns g.head)) then return plan
  return { groups, literals := plan.literals.filter fun l => need.contains l.1 }

def prepare (m : Bootstrap.Model) (s : CSchema) (reserved targets : List String) :
    Except String Plan :=
  (available m s reserved).select targets

def fromRows (p : List Fact) (reserved targets : List String) : Except String Plan := do
  let (m,s) ← Bootstrap.replay (Bootstrap.declarations p)
  prepare m s reserved targets

def stepHeads (defs : Mu.Defs) : Except String (List String) := do
  let .q entries ← Mu.evPure defs givenFuel (.s "k:step_heads") (.q #[])
    | throw "missing k:step_heads"
  entries.toList.mapM fun
    | .s ft => pure ft
    | _ => throw "invalid transition head"

def forPopulation (defs : Mu.Defs) (p : List Fact) : Except String Plan := do
  let (m,s) ← Bootstrap.replay (Bootstrap.declarations p)
  return available m s (← stepHeads defs)

end Core.KernelRecipes
