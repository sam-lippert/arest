import LambdaHost.Core.Create
/-
THE CORE'S FORMS AS LAMBDA. A form is written in lambda's notation, which every host reads (A an atom, N a number or a
selector, S a sequence, K a constant, PHI the empty sequence), in the combining forms every host evaluates: COMP, CONS,
COND, ALPHA, CONST, WHILE. The two forms the hosts lack are written in theirs: a filter is flatten ∘ α(p → [id]; φ̄),
and an iteration n times is a WHILE over [count, value] that steps while the count is below n, so the form iterated is
written once (n compositions where n passes the mu's largest number). The core's concat is lambda's theta:flatten, its
member lambda's theta:member and its dedup lambda's theta:dedup; its length is lambda's length, answering a number.

Under lambda's own mu, the form this writes (Core.Bridge's Form.toV, the same object as a value) answers what evF
answers, proved (Core.bridge). That the text written here reads back, by each host's parser, as that object, and that
the hosts other than the Lean host evaluate as the mu does, is held by generated tests (EmitTests.lean writes them;
each host runs them as it runs lambda's own).
-/
namespace Core

/-- A text as lambda writes a quoted string: a quote, a backslash, a line break, a carriage return and a tab escaped, as
every host's reader takes them. -/
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => c.toString) ++ "\""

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
  | .prim "value:text_add" => "S(A(\"COMP\"), A(\"value:text\"), A(\"value:add\"))"
  | .prim p => s!"A({quote (primName p)})"
  | .sel k => s!"N({k})"
  | .const c => s!"K({c.lambda})"
  | .comp f g => s!"S(A(\"COMP\"), {f.lambda}, {g.lambda})"
  | .pair f g => s!"S(A(\"CONS\"), {f.lambda}, {g.lambda})"
  | .alpha f => s!"S(A(\"ALPHA\"), {f.lambda})"
  | .filter p =>
    s!"S(A(\"COMP\"), A(\"theta:flatten\"), S(A(\"ALPHA\"), S(A(\"COND\"), {p.lambda}, S(A(\"CONS\"), A(\"id\")), K(PHI()))))"
  | .cond p f g => s!"S(A(\"COND\"), {p.lambda}, {f.lambda}, {g.lambda})"
  | .iter n f =>
    if n < 2 ^ 63 then
      s!"S(A(\"COMP\"), N(2), S(A(\"COMP\"), S(A(\"WHILE\"), S(A(\"COMP\"), A(\"gt\"), S(A(\"CONS\"), K(N({n})), N(1))), " ++
        s!"S(A(\"CONS\"), S(A(\"COMP\"), A(\"+\"), S(A(\"CONS\"), N(1), K(N(1)))), S(A(\"COMP\"), {f.lambda}, N(2)))), " ++
        "S(A(\"CONS\"), K(N(0)), A(\"id\"))))"
    else iterText n f.lambda
  | .insert f => s!"S(A(\"INSERT\"), {f.lambda})"
where
  /-- n compositions of a form's text, the n-th outermost: an iteration whose count the mu's numbers cannot hold. -/
  iterText : Nat → String → String
    | 0, _ => "A(\"id\")"
    | n + 1, t => s!"S(A(\"COMP\"), {iterText n t}, {t})"

/-- A lambda test that the host answers `form` applied to `input` as evF does, or none where evF answers ⊥. -/
def emitTest (name : String) (form : Form) (input : Obj) : Option String :=
  (evF form input).map fun out =>
    s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {form.lambda}, K({input.lambda})), K({out.lambda}))));"

end Core
