import Ast.Words
/-! An object in the words of the shared file: calls of A, N, K, S and PHI. -/
namespace Ast
open Sq

def escaped (s : String) : String :=
  Text.swap (Text.swap (Text.swap (Text.swap (Text.swap s "\\" "\\\\") "\"" "\\\"") "\n" "\\n") "\r" "\\r") "\t" "\\t"
/-- A numeral that every language has a number for, which `N` says. -/
def short (s : String) : Bool := Text.allDigits s && Text.size s < 10 && (s == "0" || !Text.starts s "0")
/-- Objects within one another are at most this deep. -/
def sourceOf : Nat → Ob → String
  | 0, _ => ""
  | deep + 1, x =>
    if x.atomic then let s := x.shown; if short s then "N(" ++ s ++ ")" else "A(\"" ++ escaped s ++ "\")"
    else if x.isNil then "PHI()"
    else "S(" ++ Text.join "," (each (sourceOf deep) x.items) ++ ")"
def source (x : Ob) : String := sourceOf 1000 x

end Ast
