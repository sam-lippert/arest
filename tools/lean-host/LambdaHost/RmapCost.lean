/-
WHAT A SCHEMA CHANGE ASKS OF STORAGE, CALCULATED. Codd's relations at the grain the metamodel holds them: each fact
type is an n-ary relation over its role players, with the roles its uniqueness spans. The relational map decides where
each is stored: a fact type whose uniqueness spans one role is absorbed into the relation of that role's player (each
of those entities has at most one fact of it), as a place of that relation; one whose uniqueness spans every role is a
relation of its own, of its arity; an entity type identified by an id is a relation keyed by it. A schema change is
installed by what takes storage from the old map to the new: a relation the old map lacks is created with its places;
a place an existing relation lacks is added.

Proved, by Lean evaluating the definitions over the scenario: entity type A with one fact type, a second fact type of
A, the same for B, then a many-to-many fact type between A and B whose uniqueness spans both roles.
  scenario_ops: five operations: A's relation created with its id and first place, a place added, the same for B, and
    the many-to-many fact type's own relation of two places.
  b_independent: declaring B asks the same of storage whether or not A was declared first.
  scenario_registered: so the change costs three relation creations (two of two places, one of two places) and two
    place additions, at a host's cost for each, and the declaration rows the reader writes.
  runtime_eq: a host's runtime for the scenario is its time per application times the applications, plus each of
    those operations at its cost on that host.
-/
namespace RmapCost

/-- A fact type: its name, its role players in order, and the positions its uniqueness spans. -/
structure FT where
  name : String
  players : List String
  spans : List Nat

/-- A schema: the entity types (each identified by an id) and the fact types. -/
structure Schema where
  ents : List String
  fts : List FT

/-- The entity type a fact type is absorbed into: the player of the one role its uniqueness spans, if it spans one. -/
def absorbedInto (f : FT) : Option String :=
  match f.spans with
  | [i] => f.players[i]?
  | _ => none

/-- An entity type's relation: its id and a place for each fact type absorbed into it. -/
def relation (fts : List FT) (e : String) : List String :=
  "id" :: (fts.filter fun f => absorbedInto f == some e).map FT.name

/-- The fact types stored as relations of their own: a place for each role. -/
def own (fts : List FT) : List (String × List String) :=
  (fts.filter fun f => absorbedInto f == none).map fun f => (f.name, f.players)

/-- The relational map. -/
def rmap (s : Schema) : List (String × List String) := s.ents.map (fun e => (e, relation s.fts e)) ++ own s.fts

/-- What storage is asked. -/
inductive Op where
  | createRelation (name : String) (places : List String)
  | addPlace (name place : String)
deriving DecidableEq, Repr

/-- The places of the first relation of a name. -/
def lookup : List (String × List String) → String → Option (List String)
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else lookup rest n

/-- What one relation of the new map asks, against the old map. -/
def relOps (old : List (String × List String)) (p : String × List String) : List Op :=
  match lookup old p.1 with
  | none => [Op.createRelation p.1 p.2]
  | some oc => (p.2.filter fun c => !oc.contains c).map (Op.addPlace p.1)

/-- What takes storage from one map to another. -/
def ops (old new : List (String × List String)) : List Op := new.flatMap (relOps old)

/-- Declare an entity type, with its first fact type. -/
def declare (s : Schema) (e : String) (f : FT) : Schema := ⟨s.ents ++ [e], s.fts ++ [f]⟩

/-- Add a fact type. -/
def addFact (s : Schema) (f : FT) : Schema := ⟨s.ents, s.fts ++ [f]⟩

/-- A functional fact type of an entity type: `E has V`, its uniqueness on the entity's role. -/
def has (e n : String) : FT := ⟨n, [e, n], [0]⟩

/-- A many-to-many fact type between two entity types: its uniqueness spans both roles. -/
def manyToMany (n a b : String) : FT := ⟨n, [a, b], [0, 1]⟩

def s0 : Schema := ⟨[], []⟩
def s1 : Schema := declare s0 "A" (has "A" "a1")
def s2 : Schema := addFact s1 (has "A" "a2")
def s3 : Schema := declare s2 "B" (has "B" "b1")
def s4 : Schema := addFact s3 (has "B" "b2")
def s5 : Schema := addFact s4 (manyToMany "AB" "A" "B")

/-- What each step asks of storage, in order. -/
def scenarioOps : List Op :=
  ops (rmap s0) (rmap s1) ++ ops (rmap s1) (rmap s2) ++ ops (rmap s2) (rmap s3) ++ ops (rmap s3) (rmap s4) ++
    ops (rmap s4) (rmap s5)

/-- Five operations: each entity type's relation with its id and first place, a place for each second fact type, and
the many-to-many fact type's own relation over both roles. -/
theorem scenario_ops :
    scenarioOps = [Op.createRelation "A" ["id", "a1"], Op.addPlace "A" "a2", Op.createRelation "B" ["id", "b1"],
      Op.addPlace "B" "b2", Op.createRelation "AB" ["A", "B"]] := by
  rfl

/-- Declaring B asks the same of storage whether or not A was declared first. -/
theorem b_independent :
    ops (rmap s2) (rmap s3) = ops (rmap s0) (rmap (declare s0 "B" (has "B" "b1"))) ∧
    ops (rmap s3) (rmap s4) = ops (rmap (declare s0 "B" (has "B" "b1")))
      (rmap (addFact (declare s0 "B" (has "B" "b1")) (has "B" "b2"))) := by
  exact ⟨rfl, rfl⟩

/-- A host's cost for each operation: creating a relation of n places, adding a place. -/
def opCost (cCreate : Nat → Nat) (cPlace : Nat) : Op → Nat
  | .createRelation _ places => cCreate places.length
  | .addPlace _ _ => cPlace

/-- In storage operations: three relations of two places created, two places added. -/
theorem scenario_registered (cCreate : Nat → Nat) (cPlace : Nat) :
    (scenarioOps.map (opCost cCreate cPlace)).sum = 3 * cCreate 2 + 2 * cPlace := by
  rw [scenario_ops]
  simp [opCost]
  omega

/-- A host's runtime for the scenario: its time per application `y` times the applications `x`, the storage
operations at its cost for each, and the reader's declaration rows (kE for each of the two entity types, kF for each
of the five fact types), each a row written at `cRow`. -/
def runtime (y x : Nat) (cCreate : Nat → Nat) (cPlace cRow kE kF : Nat) : Nat :=
  y * x + (scenarioOps.map (opCost cCreate cPlace)).sum + (2 * kE + 5 * kF) * cRow

theorem runtime_eq (y x : Nat) (cCreate : Nat → Nat) (cPlace cRow kE kF : Nat) :
    runtime y x cCreate cPlace cRow kE kF = y * x + 3 * cCreate 2 + 2 * cPlace + (2 * kE + 5 * kF) * cRow := by
  simp only [runtime, scenario_registered]
  omega

end RmapCost
