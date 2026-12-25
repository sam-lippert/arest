import LambdaHost.Core.Exact

namespace Core
open Mu Algebra

/-! # What a change can reach by its fact types alone -/

/-- Dependency analysis only. A change can invalidate a denied leg or alter an aggregate, so every leg is followed. -/
def impactSchema (S : CSchema) : CSchema :=
  { S with rules := S.lv.map fun r => { r with legs := r.legs.map fun l => { l with neg := false } } }

/-- Each fact type with the heads a change to it can reach. -/
abbrev Impact := List (String × List String)

def impactOf (S : CSchema) (roots : List String) : Impact :=
  let graph := impactSchema S
  -- the graph's rules by position and their index formed once for every root (chOf forms them per call)
  let rs := graph.rules.toArray
  let ix := saidIndex rs
  roots.eraseDups.map fun k => (k, chOfWith graph rs ix k)

end Core
