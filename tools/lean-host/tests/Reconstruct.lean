import LambdaHost.Core.Seed
import Lean.Data.Json

open Core

-- The columns in these rows are the primary arguments. Deliberately scramble only
-- their enumeration. Losing an explicit position must invalidate the projection.
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let json ← IO.ofExcept (Lean.Json.parse input)
  let rows : List Fact ← IO.ofExcept (Lean.fromJson? json)
  let some result := bootstrap rows.reverse | throw (IO.userError "unreadable seed")
  unless result == metaSchema && rows.isPerm seed do
    throw (IO.userError "the stored seed and the proved seed differ")
  let loss := rows.erase (atPos, ["FactTypeHasRole.2", "2", "FactTypeHasRole.primary"])
  unless (bootstrap loss).isNone do throw (IO.userError "missing position accepted")
  let conflict := (atPos, ["FactTypeHasRole.1", "2", "FactTypeHasRole.primary"]) :: rows
  unless (bootstrap conflict).isNone do throw (IO.userError "conflicting position accepted")
  -- Moving only the explicit positions changes which column the same role spans.
  -- Against the unchanged primary tuples, this gives each fact type at most one role.
  let moved := rows.map fun row => match row with
    | (ft, [r, p, "FactTypeHasRole.primary"]) =>
      if ft == atPos then (ft, [r, if p == "1" then "2" else "1", "FactTypeHasRole.primary"]) else row
    | _ => row
  let s := reflect moved
  let some u := s.ucs.find? (·.ft == hasRole) | throw (IO.userError "lost constraint")
  unless u.roles == ["FactTypeHasRole.2"] && positions s u == [0] && (bootstrap moved).isNone do
    throw (IO.userError "the reader lost the role or ignored its declared position")
  IO.println s!"reconstructed {rows.length} facts, {result.fts.length} fact types, {result.ucs.length} keys"
