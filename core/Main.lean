import Arest
open Arest
/-! Lean's own run of the definitions, which the hosts are compared with. -/

def out (s : String) : IO Unit := do if s != "" then (← IO.getStdout).putStrLn s

/-- The transition: a request gives an answer, and the state goes on. Where there is no answer all is as it was. -/
def ask (d : State) (x : List String) : IO (Reply × State) := do
  let (r, d') ← system x d
  match ← Raw.bottom.get with
  | none => return (r, d')
  | some why =>
    Raw.bottom.set none
    for l in d.world.s.values do
      match ← (Raw.query l.2.db.path false "ROLLBACK" .empty).toBaseIO with | _ => pure ()
    return ({ text := why, code := 1 }, d)

partial def lines (h : IO.FS.Stream) (d : State) : IO Unit := do
  let l ← h.getLine
  if l == "" then return
  let (r, d) ← ask d ["line", l]
  out r.text
  lines h d

def main (args : List String) : IO UInt32 := do
  let (r, d) ← ask {} args
  out r.text
  if r.next == "lines" then lines (← IO.getStdin) d
  return r.code.toUInt32
