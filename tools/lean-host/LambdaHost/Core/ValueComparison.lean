import LambdaHost.Core.Implication

/- A value comparison constraint as facts of the metamodel. Its operator compares two roles, each the first of a
sequence of its own, and the roles the path joins the two on follow them, one position for each player they share. The
whole path, with what the operator says denied, is the Role Path named after the constraint, whose rows violate it. So
the constraint's own facts follow from its path (ValueComparison.of), and a reader refuses a constraint whose path says
another. -/
namespace Core.Bootstrap

def comparesBy := "ConstraintComparesByValueComparisonOperator"

/-- An operator as the metamodel names it. -/
def opText : Join.Op → String
  | .lt => "LessThan"
  | .le => "LessThanOrEqual"
  | .gt => "GreaterThan"
  | .ge => "GreaterThanOrEqual"
  | .eq => "Equal"
  | .ne => "NotEqual"
  | .same => "Same"
  | .other => "Different"
  | .typed => "OfDataType"
  | .untyped => "NotOfDataType"

/-- The operator a name says. -/
def opNamed (v : String) : Option Join.Op := [Join.Op.lt, .le, .gt, .ge, .eq, .ne, .same, .other, .typed, .untyped].find?
  (opText · == v)

theorem opNamed_opText (op : Join.Op) : opNamed (opText op) = some op := by cases op <;> decide

structure ValueComparison where
  name : String
  op : String
  /-- Each role spanned, the number of its sequence and its position there. -/
  spans : List (String × Nat × Nat)
deriving Repr, DecidableEq

/-- The path of a constraint, named after it. -/
def ValueComparison.path (v : ValueComparison) : String := v.name ++ ".path"

/-- The value comparison constraint a test checks. Its last comparison denies the operator over the two values compared,
each read where a said leg of the path binds it first, and that role is at Position 1 of its sequence. Each variable two
said legs share is a player the path joins on, numbered from Position 2 as the path says them: the first sequence spans
the roles that read one in its own leg and in the legs between the two, and the second those in its own. A test that
compares with a constant spans one role only, and is none. -/
def ValueComparison.of (fts : List FT) (name : String) (t : Join.JRule) : Option ValueComparison := do
  let c ← t.cmps.getLast?
  let said := t.legs.filter (!·.neg)
  let bound := fun (x : Join.Arg) => match x with
    | .var _ => said.find? (·.args.contains x)
    | .val _ => none
  let rolesOf := fun (l : Join.Leg) => (fts.find? (·.name == l.ft)).map fun f => (f.roles.map Prod.fst).zip l.args
  let la ← bound c.a
  let lb ← bound c.b
  let one ← rolesOf la
  let two ← rolesOf lb
  let between ← (said.filter fun l => l != la && l != lb).mapM rolesOf
  let a ← one.find? (·.2 == c.a)
  let b ← two.find? (·.2 == c.b)
  let joins := (said.flatMap (·.args)).eraseDups.filter fun x => x != c.a && x != c.b &&
    decide (1 < (said.filter (·.args.contains x)).length) && match x with | .var _ => true | .val _ => false
  let rest := fun (n : Nat) (rs : List (String × Join.Arg)) =>
    rs.filterMap fun (r, x) => (joins.idxOf? x).map fun i => (r, n, i + 2)
  -- a role is spanned once, where it is first read
  let spans := ((a.1, 1, 1) :: (b.1, 2, 1) :: (rest 1 (one ++ between.flatten) ++ rest 2 two)).foldl
    (fun out s => if out.any (·.1 == s.1) then out else out ++ [s]) []
  return ⟨name, opText c.op.not, spans⟩

/-- The constraint's own facts. -/
def ValueComparison.describe (v : ValueComparison) : List Fact :=
  (classified, [v.name, "VC"]) :: (modality, [v.name, "Alethic"]) :: (comparesBy, [v.name, v.op]) ::
    v.spans.flatMap fun (r, n, i) => let id := v.name ++ "." ++ r
      [(Core.spans, [v.name, r]), (sequenceNo, [id, toString n]), (spanPos, [id, toString i])]

/-- A constraint read from its facts: its operator, and each role it spans with its place. -/
def readValueComparison (ix : Index) (c : String) (roles : List String) : Except String ValueComparison := do
  let op ← one ix comparesBy c
  if (opNamed op).isNone then throw s!"invalid operator of {c}"
  let spans ← roles.mapM fun r => do
    let id := c ++ "." ++ r
    let some n := (← one ix sequenceNo id).toNat? | throw s!"invalid sequence of {id}"
    let some i := (← one ix spanPos id).toNat? | throw s!"invalid position of {id}"
    return (r, n, i)
  return ⟨c, op, spans⟩

/-- Whether two constraints say one, whatever the order of their spans. -/
def ValueComparison.agrees (v w : ValueComparison) : Bool :=
  v.name == w.name && v.op == w.op && v.spans.isPerm w.spans

end Core.Bootstrap
