import LambdaHost.Core.DefaultForms
import LambdaHost.Core.Judge
import LambdaHost.Core.Ask
import LambdaHost.Core.Check

/-! # Rules, aggregates and constraints read as joins

What a change of facts is followed through (Core.ChangeForms), and what a read of one subject asks (Core.SubjectReads),
is the legs of joins: a rule's, the join an aggregate folds, and the pairs of facts that a uniqueness constraint
compares. -/
namespace Core.Reach
open Mu Algebra

/-- The pairs of facts of a fact type alike at the roles span, the values of both in one row. -/
def alikeRule (h k : String) (n : Nat) (span : List Nat) : Join.JRule :=
  let second := (List.range n).map fun i => Join.Arg.var (if span.contains i then i else n + i)
  { head := h, out := (List.range n).map .var ++ second
    legs := [{ ft := k, args := (List.range n).map .var }, { ft := k, args := second }] }

/-- An aggregate as a rule: its join, concluding the group's key with no value at the place of what it folds to. -/
def grouped (a : Agg.ARule) : Join.JRule :=
  let key := a.jr.out.take a.nkey
  { a.jr with head := a.head, out := key.take a.pos ++ .var (nextVar a.jr) :: key.drop a.pos }

/-- The fact type whose entered facts stand under a name, or the name itself. -/
def unmark (D : List Dflt) (k : String) : String := ((D.find? (·.mark == k)).map (·.ft)).getD k

/-- A rule reading the fact types themselves in the place of the names their entered facts stand under. -/
def unmarked (D : List Dflt) (r : Join.JRule) : Join.JRule :=
  { r with legs := r.legs.map fun l => { l with ft := unmark D l.ft } }

/-- A fact under its own fact type's name. -/
def plain (D : List Dflt) (f : Fact) : Fact := (unmark D f.1, f.2)

def widths (arity : List (String × Nat)) : Std.HashMap String Nat :=
  arity.foldl (fun m (k, n) => if m.contains k then m else m.insert k n) {}

/-! ## Forms -/

def op (k : String) (f : Form) := Form.comp (.prim k) f
def bin (k : String) (x y : Form) := op k (.pair x y)
def nilF := Form.const (.q [])
def each (f xs : Form) := Form.comp (.alpha f) xs

end Core.Reach
