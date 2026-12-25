import Arest.Text
/-! What readings compile to. A fact type is applied to its arguments, and that application is the only thing a path
does with it: membership is application. Everything else is a path. A constraint is a path none of whose solutions may
hold, a rule is a path and the fact each solution states, and a guard, a link and a question are paths too. -/
namespace Arest

/-- A variable of a path or a value. -/
inductive Term where
  | var (i : Nat)
  | lit (s : String)
  deriving BEq, Repr, Inhabited, Hashable, DecidableEq

inductive Cmp where | lt | le | gt | ge | eq | ne
  deriving BEq, Repr, Inhabited, Hashable, DecidableEq

inductive Agg where | count | sum | max | min | avg
  deriving BEq, Repr, Inhabited, Hashable, DecidableEq

/-- One step of a path. -/
inductive Clause where
  /-- the fact type applied to the arguments holds -/
  | fact (f : Nat) (args : List Term)
  /-- the fact is one of those that are entered, whatever else its type follows from -/
  | row (f : Nat) (args : List Term)
  /-- no values of the locals solve the clauses: "it is not true that" -/
  | no (locals : List Nat) (cs : List Clause)
  | cmp (op : Cmp) (a b : Term)
  /-- the function named answers `out` for the arguments; without `out` it is a test -/
  | calc (fn : String) (args : List Term) (out : Option Term)
  /-- `out` is what the aggregate makes of `over`, over the solutions of the clauses that agree on `keys` -/
  | agg (op : Agg) (over : Term) (keys : List Nat) (cs : List Clause) (out : Term)
  deriving Repr, Inhabited, BEq

/-- Clauses, and the object type of each variable in them. -/
structure Path where
  vars : Array Nat := #[]
  clauses : List Clause := []
  deriving Repr, Inhabited, BEq

/-- Object types: values stand for themselves, entities are identified by the parts of their reference scheme. -/
structure OType where
  name : String
  isValue : Bool := false
  declared : Bool := false
  /-- the parts that identify it, each the name after the dot -/
  ref : Array String := #[]
  supers : Array Nat := #[]
  dtype : String := ""
  /-- the possible values: a value, or the least and the greatest of a range -/
  values : Array (String × Option String) := #[]
  /-- the fact type whose facts are its instances -/
  objectifies : Option Nat := none
  /-- declared by the metamodel, not by the app -/
  isMeta : Bool := false
  deriving Repr, Inhabited

/-- A reading: the words before, between and after its roles, and the role each place is for. -/
structure Reading where
  words : Array String
  /-- what is bound to the noun of a place by a hyphen, as `home-` -/
  adjs : Array String
  order : Array Nat
  deriving Repr, Inhabited, BEq

/-- Whether the facts of a type are entered, derived, or either, and whether what is derived is kept in a table. -/
structure Mark where
  derived : Bool := false
  entered : Bool := true
  stored : Bool := false
  deriving Repr, Inhabited, BEq

def Mark.ofString : String → Mark
  | "*" => { derived := true, entered := false }
  | "**" => { derived := true, entered := false, stored := true }
  | "+" => { derived := true }
  | "++" => { derived := true, stored := true }
  | _ => {}

def Mark.text (m : Mark) : String :=
  if !m.derived then "" else if m.entered then (if m.stored then "++" else "+") else if m.stored then "**" else "*"

inductive FactKind where
  /-- facts of a declared reading -/
  | said
  /-- the instances of an object type -/
  | isA (t : Nat)
  /-- the i-th part of what identifies an instance -/
  | part (t i : Nat)
  /-- where an instance stands in its machine -/
  | status (t : Nat)
  deriving Repr, Inhabited, BEq

structure FType where
  key : String
  readings : Array Reading
  players : Array Nat
  mark : Mark := {}
  kind : FactKind := .said
  isMeta : Bool := false
  deriving Repr, Inhabited

/-- What a constraint says of a fact type's roles, where it is of a kind the mapping or a diagram uses. -/
inductive Shape where
  | unique (f : Nat) (roles : List Nat)
  | mandatory (f : Nat) (role : Nat)
  | values (t : Nat)
  | ring (f : Nat) (kind : String)
  | subset
  | exclusion
  /-- a key over several fact types: each with the role that is part of the key -/
  | external (parts : List (Nat × Nat))
  | frequency
  | subtype (t : Nat)
  | other
  deriving Repr, Inhabited, BEq

/-- A constraint: its sentence, and the paths whose solutions offend it. -/
structure Constraint where
  text : String
  deontic : Bool := false
  shape : Shape := .other
  denials : List Path := []
  isMeta : Bool := false
  deriving Repr, Inhabited

/-- A rule: each solution of its body states its head. -/
structure Rule where
  text : String
  head : Nat
  args : List Term
  body : Path
  isMeta : Bool := false
  deriving Repr, Inhabited

structure Transition where
  name : String
  source : String
  target : String
  /-- the fact type whose facts trigger it, and the role its subject plays there -/
  trigger : Nat
  role : Nat
  /-- each guard is a list of fact types that must hold -/
  guards : List Nat := []
  deriving Repr, Inhabited

structure Machine where
  type : Nat
  initial : String
  terminal : List String := []
  status : Nat
  transitions : Array Transition := #[]
  deriving Repr, Inhabited

/-- A fact: its type and one value for each role. -/
structure Fact where
  f : Nat
  args : List String
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

structure Schema where
  types : Array OType := #[]
  facts : Array FType := #[]
  constraints : Array Constraint := #[]
  rules : Array Rule := #[]
  machines : Array Machine := #[]
  /-- the unary fact type of each object type's instances -/
  isA : Array Nat := #[]
  /-- the facts the readings say of the app's own fact types, and those they say of the schema -/
  said : Array Fact := #[]
  saidMeta : Array Fact := #[]
  /-- sentences that are not read, each with the reason -/
  unread : Array (Sentence × String) := #[]
  deriving Inhabited

namespace Schema

def tname (s : Schema) (t : Nat) : String := (s.types[t]?.map (·.name)).getD "?"

/-- The supertypes of a type, itself first. -/
partial def up (s : Schema) (t : Nat) (seen : List Nat := []) : List Nat :=
  if seen.contains t then seen else
  (s.types[t]!.supers.toList).foldl (fun acc u => s.up u acc) (seen ++ [t])

def isSub (s : Schema) (t u : Nat) : Bool := t == u || (s.up t).contains u

/-- The type that holds the identity of `t`: its topmost supertype that has no reference scheme of its own below. -/
partial def root (s : Schema) (t : Nat) : Nat :=
  let o := s.types[t]!
  if o.ref.size > 0 || o.objectifies.isSome then t else
  match o.supers[0]? with
  | some u => if u == t then t else s.root u
  | none => t

/-- The direct and indirect subtypes of a type, itself first. -/
def down (s : Schema) (t : Nat) : List Nat :=
  t :: ((List.range s.types.size).filter fun u => u != t && s.isSub u t)

end Schema

/-! ### Clauses, as they are walked -/

def Term.vars : Term → List Nat
  | .var i => [i]
  | .lit _ => []

mutual
/-- Every variable of a clause. -/
def Clause.vars : Clause → List Nat
  | .fact _ args | .row _ args => args.flatMap Term.vars
  | .no locals cs => locals ++ varsAll cs
  | .cmp _ a b => a.vars ++ b.vars
  | .calc _ args out => args.flatMap Term.vars ++ (out.map Term.vars).getD []
  | .agg _ over keys cs out => over.vars ++ keys ++ varsAll cs ++ out.vars
def varsAll : List Clause → List Nat
  | [] => []
  | c :: cs => c.vars ++ varsAll cs
end

mutual
/-- The variables a clause shares with what stands beside it. -/
def Clause.outer : Clause → List Nat
  | .no locals cs => (outerAll cs).filter (!locals.contains ·)
  | .agg _ _ keys _ out => keys ++ out.vars
  | .fact _ args | .row _ args => args.flatMap Term.vars
  | .cmp _ a b => a.vars ++ b.vars
  | .calc _ args out => args.flatMap Term.vars ++ (out.map Term.vars).getD []
def outerAll : List Clause → List Nat
  | [] => []
  | c :: cs => c.outer ++ outerAll cs
end

mutual
/-- Every application of a fact type in a clause, those under a denial and an aggregate too. -/
def Clause.legs : Clause → List (Nat × List Term)
  | .fact f args | .row f args => [(f, args)]
  | .no _ cs => legsAll cs
  | .agg _ _ _ cs _ => legsAll cs
  | _ => []
def legsAll : List Clause → List (Nat × List Term)
  | [] => []
  | c :: cs => c.legs ++ legsAll cs
end

def Term.ren (r : Nat → Nat) : Term → Term
  | .var i => .var (r i)
  | t => t

mutual
/-- The clause over other variables. -/
def Clause.ren (r : Nat → Nat) : Clause → Clause
  | .fact f args => .fact f (args.map (Term.ren r))
  | .row f args => .row f (args.map (Term.ren r))
  | .no locals cs => .no (locals.map r) (renAll r cs)
  | .cmp op a b => .cmp op (a.ren r) (b.ren r)
  | .calc fn args out => .calc fn (args.map (Term.ren r)) (out.map (Term.ren r))
  | .agg op over keys cs out => .agg op (over.ren r) (keys.map r) (renAll r cs) (out.ren r)
def renAll (r : Nat → Nat) : List Clause → List Clause
  | [] => []
  | c :: cs => c.ren r :: renAll r cs
end

end Arest
