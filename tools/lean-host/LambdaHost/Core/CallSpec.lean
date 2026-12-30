import LambdaHost.Core.Fed

namespace Core.Calls

/-- The physical read is in primary role order. A name and its reading refer to one fact type. -/
structure Model where
  read : String → Option (String × Nat)
  name : String → Option String
  wording : String → Option (String × List String × String)
  /-- Role identity, fact type and zero-based index in its primary reading.
  Only a package without the metamodel lacks this relation. -/
  roles : Option (List (String × String × Nat)) := none
  /-- Whether rules alone conclude a fact type. A fact that such a type does not hold is known not to be, and
  one that a person or a call could have entered is not. -/
  closed : String → Bool := fun _ => false
  /-- Whether the second role of a fact type is played by a number. -/
  counted : String → Bool := fun _ => false

/-- A performed Function's bindings. In the binary step to the subject, the index selects the
entity. Each other role index selects the value sent, in primary role order, counted from zero. -/
structure Spec where
  base : Fed.Spec
  via : Option (String × Nat) := none
  sends : List (String × Nat × String) := []
  queryRoles : List (String × Nat × String) := []
  headerRoles : List (String × Nat × String) := []
  lists : List (String × String) := []
  orders : List (String × String) := []
  fills : List (String × String) := []
  /-- The fields that are a number: the path and its numeral. -/
  numbers : List (String × String) := []
  /-- The fields that are true or false: the path and the word. -/
  truths : List (String × String) := []
  /-- The roles that the subject of the call plays itself. The value sent for such a role is the subject. -/
  own : List (String × Nat) := []
  success : List (String × Nat) := []
  /-- Whether the Function is read again until its answer yields. -/
  reread : Bool := false
  federation : String := ""
  missing : List String := []

end Core.Calls
