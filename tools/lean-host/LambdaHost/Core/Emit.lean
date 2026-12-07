import LambdaHost.Core.Create
/-
THE CORE'S FORMS AS LAMBDA. A form is written in lambda's notation, which every host reads (A an atom, N a number or a
selector, S a sequence, K a constant, PHI the empty sequence), in the combining forms every host evaluates: COMP, CONS,
COND, ALPHA, CONST. The two forms the hosts lack are written in theirs: a filter is flatten ∘ α(p → [id]; φ̄), and an
iteration n times is n compositions. The core's concat is lambda's theta:flatten, its member lambda's theta:member and
its dedup lambda's theta:dedup; its length is lambda's length, answering a number.

Under lambda's own mu, the form this writes (Core.Bridge's Form.toV, the same object as a value) answers what evF
answers, proved (Core.bridge). That the text written here reads back, by each host's parser, as that object, and that
the hosts other than the Lean host evaluate as the mu does, is held by generated tests (EmitTests.lean writes them;
each host runs them as it runs lambda's own).
-/
namespace Core

/-- A text as lambda writes a quoted string. -/
def quote (s : String) : String :=
  "\"" ++ (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString).foldl (· ++ ·) ""
    ++ "\""

/-- An object as lambda data. -/
partial def Obj.lambda : Obj → String
  | .a s => s!"A({quote s})"
  | .n k => s!"N({k})"
  | .q [] => "PHI()"
  | .q xs => "S(" ++ ", ".intercalate (xs.map Obj.lambda) ++ ")"

/-- A primitive's name in lambda. -/
def primName : String → String
  | "concat" => "theta:flatten"
  | "member" => "theta:member"
  | "dedup" => "theta:dedup"
  | p => p

/-- A form as lambda. -/
def Form.lambda : Form → String
  | .prim p => s!"A({quote (primName p)})"
  | .sel k => s!"N({k})"
  | .const c => s!"K({c.lambda})"
  | .comp f g => s!"S(A(\"COMP\"), {f.lambda}, {g.lambda})"
  | .pair f g => s!"S(A(\"CONS\"), {f.lambda}, {g.lambda})"
  | .alpha f => s!"S(A(\"ALPHA\"), {f.lambda})"
  | .filter p =>
    s!"S(A(\"COMP\"), A(\"theta:flatten\"), S(A(\"ALPHA\"), S(A(\"COND\"), {p.lambda}, S(A(\"CONS\"), A(\"id\")), K(PHI()))))"
  | .cond p f g => s!"S(A(\"COND\"), {p.lambda}, {f.lambda}, {g.lambda})"
  | .iter 0 _ => "A(\"id\")"
  | .iter (n + 1) f => s!"S(A(\"COMP\"), {(Form.iter n f).lambda}, {f.lambda})"

/-- A lambda test that the host answers `form` applied to `input` as evF does, or none where evF answers ⊥. -/
def emitTest (name : String) (form : Form) (input : Obj) : Option String :=
  (evF form input).map fun out =>
    s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {form.lambda}, K({input.lambda})), K({out.lambda}))));"

end Core
