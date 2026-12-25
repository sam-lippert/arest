import Arest
open Arest
/-! Lean's own run of the definitions, which the hosts are compared with. -/

def out (s : String) : IO Unit := do if s != "" then (← IO.getStdout).putStrLn s

partial def lines (h : IO.FS.Stream) (d : State) : IO Unit := do
  let l ← h.getLine
  if l == "" then return
  match ← (system ["line", l] d).toBaseIO with
  | .ok (r, d) => out r.text; lines h d
  | .error e => out e

def main (args : List String) : IO UInt32 := do
  match ← (system args {}).toBaseIO with
  | .error e => out e; return 1
  | .ok (r, d) =>
    out r.text
    if r.next == "lines" then lines (← IO.getStdin) d
    return r.code.toUInt32
