import LambdaHost.Core.Impact

namespace Core
open Mu Algebra

/-! Signed changes. A deletion, a denial or a changed aggregate can withdraw
support. Recompute the affected heads from all of their producers, keeping
the others as inputs. The stored graph is already closed. -/

/-- Each fact type with the heads a change to it can reach. -/
abbrev Impact := List (String × List String)

def impactOf (S : CSchema) (roots : List String) : Impact :=
  let graph := impactSchema S
  -- the graph's rules by position and their index formed once for every root (chOf forms them per call)
  let rs := graph.rules.toArray
  let ix := saidIndex rs
  roots.eraseDups.map fun k => (k, chOfWith graph rs ix k)

/-- Over ⟨population, affected types⟩, select the producers for the first
round of the stratum. Later rounds already ask only rules reading a new
fact. By impact closure those rules also have affected heads. -/
def repairStratumV (R : List Join.JRule) (A : List Agg.ARule) : V :=
  let pick (k : String) (f : Form) : Form :=
    .cond (.comp (.prim "member") (.pair (.const (.a k)) (.sel 2))) (.comp f (.sel 1)) (.const (.q []))
  let aggs : Form := .pair (.comp (.prim "concat")
    (listF (.sel 1 :: A.map fun a => pick a.head (Agg.aggF a)))) (.sel 2)
  let Ts := allTypes R
  let first : Form := .comp (catF (R.map fun r => pick r.head (lacksRF Ts r)))
    (.pair (.comp (slicesF Ts) (.sel 1)) (.sel 2))
  let close := form "COMP" [(Form.sel 1).toV, roundsV R, (Form.pair (.sel 1) first).toV]
  let paired := if R.isEmpty then (Form.prim "id").toV else form "CONS" [close, (Form.sel 2).toV]
  if A.isEmpty then paired else form "COMP" [paired, aggs.toV]

/-- Preserve the original stratum boundaries, including those imposed by
negation and aggregates. Only the selected heads are initially absent. -/
def repairModelV (S : CSchema) : V :=
  (strataA S).foldr (fun (rs, aggs) rest => form "COMP" [rest, repairStratumV rs aggs]) (Form.sel 1).toV

end Core
