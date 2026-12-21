import LambdaHost.Core.ProcessDeadline
import LambdaHost.Core.ScreenDeadline

/- Synthetic charges exercise the admission boundary. They carry no
timing claim about a board, firmware, transport or deployed workload. -/
namespace Deadline.Uefi.Tests
open Mu Algebra Core

-- Select the resource from the decoded request. The response must also
-- go through system:show, which calls a priced registration.
private def defs : Defs :=
  Std.HashMap.ofList [("main:api", .n 3), ("system:show", .s "test:format")]

private def reg : Reg
  | "test:format" => some fun
      | .s s => .ok (.s ("reply/" ++ s))
      | _ => .error "expected resource"
  | _ => none

private def rates : Rates where
  stepNs := 2
  extraNs name x _ := if name != "test:format" then none else
    match x with
    | .s "fast" => some 4
    | .s "slow" => some 14
    | _ => none

private def board : Board := ⟨rates, 3, 5⟩
private def limit : Limit := ⟨2, 4, 30⟩
private def request (s : String) : Request := ⟨#[], "POST", s, "tester", [], "reply/" ++ s⟩

-- Two calls of two steps each. Framing and interference contribute
-- eight more units, then the registration contributes four or fourteen.
#guard check defs reg board limit (request "fast") == some 20
#guard check defs reg board limit (request "slow") == some 30
#guard check defs reg board {limit with deadlineNs := 29} (request "slow") == none
#guard check defs reg board {limit with depth := 1} (request "fast") == none
-- Each call fits three steps on its own. Together they exceed three.
#guard check defs reg board {limit with steps := 3} (request "fast") == none
#guard check defs reg board limit (request "unpriced") == none
#guard check defs reg board limit {(request "fast") with expected := "fast"} == none
#guard check (defs.erase "system:show") reg board limit (request "fast") == none

-- Two children, up to four measurements at one unit per call, two
-- paints at two units each and two more units for arrangement.
private def grid : Screen.Price := ⟨2,1,2,2⟩
#guard Screen.admit defs reg board limit (request "fast") grid 2 == some 30
#guard Screen.admit defs reg board limit (request "slow") grid 2 == none
#guard Screen.admit defs reg board {limit with deadlineNs := 100} (request "fast") grid 3 == none
#guard Screen.admit defs reg board limit (request "unpriced") grid 0 == none
#guard check defs reg {board with rates := {rates with stepNs := 0}} limit (request "fast") == none

private def edge (name src dst : String) : List Fact :=
  let m := gateOpsMachine
  [(m.defined, [name, m.smd]), (m.«from», [name, src]), (m.to, [name, dst])]

private def path := edge "open" "A" "B" ++ edge "finish" "B" "C"
private def workload : List Scenario := [⟨"open", request "fast"⟩, ⟨"finish", request "slow"⟩]
private def estimate := processNs defs reg board limit gateOpsMachine

#guard estimate path workload "A" none == some 50
#guard meetsDeadline defs reg board limit gateOpsMachine path workload "A" none 50
#guard !meetsDeadline defs reg board limit gateOpsMachine path workload "A" none 49
#guard estimate gateOps [⟨"t1", request "fast"⟩] "Draft" none == some 20
#guard estimate gateOps [⟨"t2", request "fast"⟩] "Draft" none == none
#guard estimate path workload "A" (some 1) == some 20
#guard estimate path workload "C" none == some 0
#guard estimate path workload "absent" none == none
#guard estimate path [] "A" none == none
#guard estimate path workload.tail "A" none == none
#guard estimate path (⟨"absent", request "fast"⟩ :: workload) "A" none == none
#guard estimate path (⟨"open", request "unpriced"⟩ :: workload) "A" none == none
#guard estimate ((gateOpsMachine.defined, ["incomplete", gateOpsMachine.smd]) :: path)
  workload "A" none == none
#guard estimate ((gateOpsMachine.to, ["open"]) :: path) workload "A" none == none

private def cycle := edge "open" "A" "B" ++ edge "finish" "B" "A"
#guard estimate cycle workload "A" none == none
#guard !meetsDeadline defs reg board limit gateOpsMachine cycle workload "A" none 1000
#guard estimate cycle workload "A" (some 0) == some 0
#guard estimate cycle workload "A" (some 3) == some 70

-- Collapsing names onto the same endpoints must take the larger charge
-- and still require a scenario for each distinct transition.
private def parallel := edge "open" "A" "B" ++ edge "finish" "A" "B"
#guard estimate parallel workload "A" none == some 30
#guard estimate parallel workload.reverse "A" none == some 30
#guard estimate parallel workload.tail "A" none == none
#guard estimate path (⟨"open", request "slow"⟩ :: workload) "A" none == some 60

end Deadline.Uefi.Tests
