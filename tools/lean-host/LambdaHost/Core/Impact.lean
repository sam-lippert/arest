import LambdaHost.Core.Exact

namespace Core
open Finiteness

/-- Dependency analysis only. Changes can invalidate a denied leg or alter an
aggregate. Follow every leg when computing the heads to revisit. -/
def impactSchema (S : CSchema) : CSchema :=
  { S with rules := S.lv.map fun r => { r with legs := r.legs.map fun l => { l with neg := false } } }

end Core
