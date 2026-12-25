import LambdaHost.Core.Bridge
import LambdaHost.Text
/-
THE CORE'S FORMS AS LAMBDA'S TEXT. A form is written as the text of the value it is to the mu (Core.Bridge: Form.toV),
in the one grammar and by the one writer the census writes an app with (Text.write), so what is proved of that value is
of the text: read back it is the value written (Text.value_chars). EmitTests.lean writes the forms so with what evF
answers of them, and tests/evaluator.py holds each host to it.
-/
namespace Core

/-- An object as lambda data. -/
def Obj.lambda (x : Obj) : String := Text.write x.toV

/-- A form as lambda. -/
def Form.lambda (f : Form) : String := Text.write f.toV

/-- A lambda test that the host answers `form` applied to `input` as evF does, or none where evF answers ⊥. -/
def emitTest (name : String) (form : Form) (input : Obj) : Option String :=
  (evF form input).map fun out =>
    s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {form.lambda}, K({input.lambda})), K({out.lambda}))));"

end Core
