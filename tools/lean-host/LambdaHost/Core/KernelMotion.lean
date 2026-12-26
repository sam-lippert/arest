import LambdaHost.Core.ReplayInputs
import LambdaHost.Core.Tables

/-! Bind the read-only kernel snapshot to the same guarded walk as the
generated server. Stored machine state, derived passage history and the
instance's visible status have distinct keys and producers. -/
namespace Core.KernelMotion
open Serve

structure Context where
  model : Bootstrap.Model
  program : CSchema
  reserved : List String

def context (m : Bootstrap.Model) (s : CSchema) (reserved : List String) : Context :=
  ⟨m,s,reserved⟩

def Context.owns (c : Context) (head : String) :=
  c.reserved.contains head || Core.foldHeads.contains head

private def keys : OrientKeys := {}
private def traceKey : String := Core.foldHeads.headD ""

/-- A machine rule can only see memberships of types for which some
definition exists when the two legs share the very same type argument.
Never install this restricted index on the public instance relation. -/
private def Context.governed (c : Context) (k : String) : Bool :=
  let rules := (c.program.rules ++ c.program.aggs.map (·.jr)).filter (·.head == k)
  rules.any (fun r => r.legs.any (·.ft == keys.inst)) && rules.all fun r =>
    r.legs.all fun l => l.ft != keys.inst || (l.args.length == 2 && r.legs.any fun g =>
      !g.neg && g.ft == keys.gov && g.args[1]? == l.args[1]?)

/-- Select dependencies in the order checked at admission. The kernel
decides when to bind each relation and when to drop the bindings. -/
private def Context.orderFor (c : Context) (heads targets : List String) : V := Id.run do
  let mut need := targets
  let rs := c.program.rules ++ c.program.aggs.map (·.jr)
  for head in heads.reverse do
    if need.contains head then
      for r in rs do
        if r.head == head then
          for l in r.legs do
            if !need.contains l.ft then need := l.ft :: need
  let selected := heads.filter fun h => need.contains h && !c.owns h
  return .q (selected.toArray.map fun k => .q #[.s k, Mu.tv (c.governed k)])

/-- Recover the filing table from primary roles, all supertype paths
and object kinds. Use the server's position test and filing builder. -/
private def Context.filing (c : Context) : Filing :=
  inputFiling c.model (inputPlaces c.model c.program) keys.inst

private def Context.machines (c : Context) : Except String (List Serve.Machine) := do
  let (ms, skipped) := inputMachines c.model c.program
  unless skipped.isEmpty do throw s!"{skipped.length} unresolved machine transitions"
  return ms

/-- Serialize declared step order and one-based event roles as data. -/
def encode (ms : List Serve.Machine) : V :=
  .q (ms.toArray.map fun m => .q #[.s m.ty, .s m.start, .q (m.steps.toArray.map fun st =>
    .q #[.s st.tr, .s st.src, .s st.dst, .s st.k, .n st.pos])])

/-- Resolve declarations and file the snapshot once. The plan contains
only data. The deployed evaluator supplies initial state, discovers live
guard dependencies, walks, records passages and rebinds status rules. -/
def Context.prepare (c : Context)
    (seeds : List (String × List V)) (heads : List String) (p : List Fact) : Except String (List Fact × V) := do
  let ms ← c.machines
  let entered := p.filter fun f => f.1 != keys.cur && f.1 != traceKey
  let types := (ofType entered keys.gov).filterMap (·[1]?)
  let filedRows := if types.isEmpty then [] else
    (filed keys.inst c.filing entered).filter (fun f => f.2[1]?.any types.contains)
  let base := entered ++ filedRows.eraseDups
  let members := ((ofType base keys.inst).filter (fun xs => xs[1]?.any types.contains)).eraseDups
  let targets := heads.filter (fun h => h == keys.cur || c.governed h)
  let missing := (c.model.modes.map Prod.fst).filter (!heads.contains ·)
  let plan := V.q #[.s keys.inst, .s keys.cur, .s traceKey, encode ms,
    .q (members.toArray.map fun vs => .q (vs.toArray.map V.s)),
    .q (seeds.toArray.map fun (k,ps) => .q #[.s k,.q ps.toArray]),
    c.orderFor heads (seeds.map Prod.fst), c.orderFor heads targets, .q (missing.toArray.map V.s)]
  return (base,plan)

end Core.KernelMotion
