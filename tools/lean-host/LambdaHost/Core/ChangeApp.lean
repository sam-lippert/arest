import LambdaHost.Core.Serve

/-! # The definitions of an app's changes

What gives a membership besides a rule is a row kept under its type or one below it. What gives the Status of an
instance that has passed a Transition is that it has, unless it stands in another now: a move takes the one before. -/
namespace Core.Change
open Reach (op bin each)

/-- Names, each once, in their order. -/
def distinct (xs : List String) : List String :=
  (xs.foldl (init := (({} : Std.HashSet String), (#[] : Array String))) fun (seen, out) x =>
    if seen.contains x then (seen, out) else (seen.insert x, out.push x)).2.toList

/-- The fact types that a change is followed by. -/
def typesOf (A : Serve.App) : List String := distinct (A.arity.map (·.1) ++ [A.kept])

def sourceOf (A : Serve.App) (wording : List (Join.JRule × String) := []) : Source :=
  let S := A.whole
  let D := A.duties
  let arity := Reach.widths A.arity
  let kinds := distinct (A.up.map (·.1) ++ A.fl.flatMap (fun (_, rs) => rs.flatMap (·.2)) ++ A.ms.map (·.ty))
  -- whether one is an instance is asked where no filing says so (Subject.narrow_same)
  let narrowed := fun (C : CSchema) =>
    if A.rolesOk then { C with mcs := C.mcs.map (A.filing.narrow A.ik A.roles.opened) } else C
  let source : Source := {
    S
    refuse := checksOf must arity A.S A.ns A.updates
    warn := checksOf ought arity D A.says.dns A.updates
    owed := owedOf must (narrowed A.S) A.ns
    owing := owedOf ought (narrowed D) A.says.dns
    apart := A.apart.map fun k => (k, kinds)
    types := typesOf A
    subjects := Serve.triggers A
    wording }
  let E := source.setting
  let below := A.up.foldl (init := ({} : Std.HashMap String (List String))) fun m (t, us) =>
    us.foldl (fun m u => m.insert u (t :: m.getD u [])) m
  let member := fun (t : String) =>
    let rows := joinF E
      { head := A.kept, out := [.var 0, .var 1], legs := [⟨A.ik, [.var 0, .val t], false⟩, ⟨A.kept, [.var 0, .var 1], false⟩] }
    let mine := Form.comp (.filter (bin "member" (.sel 3) (.const (.q ((t :: below.getD t []).map .a))))) rows
    (A.ik ++ " " ++ t, op "dedup" (each (Core.listF [.const (.a A.ik), .sel 2, .const (.a t)]) mine))
  let stood := joinF E
    { head := A.cur, out := [.var 0, .var 1], legs := [⟨A.cur, [.var 0, .var 1], false⟩, ⟨A.passed, [.var 0, .var 2], false⟩,
      ⟨A.cur, [.var 0, .var 3], true⟩] }
  { source with
    given := (if A.ik.isEmpty then [] else kinds.map member) ++
      if A.passed.isEmpty then [] else [(A.cur, op "dedup" stood)] }

/-- What following a change reads of the store: each fact type with the role it is read at, counted from 1, or whole. -/
def asked (A : Serve.App) : List (String × Option Nat) :=
  (sourceOf A).asks ++ (if A.ik.isEmpty then [] else [(A.kept, some 1)]) ++
    if A.passed.isEmpty then [] else [(A.passed, some 1), (A.cur, some 1)]

/-- What a write asks of each fact type the app holds (Serve.filedF, Serve.derivedF). -/
def kindsOf (A : Serve.App) : List (String × (Unit → V)) :=
  let ix := A.fl.index
  let heads := (Std.HashSet.ofList (ruleHeads A.S.lv)).filter fun k => !([A.ik, A.cur, A.passed].contains k)
  let triggers := Std.HashSet.ofList (Serve.eventKeys A.ms)
  let given := Std.HashSet.ofList (Serve.Motion.given A)
  let t := fun (b : Bool) => if b then Core.T else Core.F
  (typesOf A).flatMap fun k =>
    [("files " ++ k, fun _ => (Serve.filesF (ix.getD k [])).toV),
     ("kind " ++ k, fun _ => (Form.const (.q [t (heads.contains k), t (triggers.contains k), t (given.contains k)])).toV)]

end Core.Change
