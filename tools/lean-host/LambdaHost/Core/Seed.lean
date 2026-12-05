/-
THE CORE, BOOTSTRAPPED: A METASCHEMA THAT DESCRIBES ITSELF, APPLIED BY METACOMPOSITION. The specification lambda is
rebuilt from. Everything a store holds is an object (an atom, or a sequence of objects); the state D is a sequence of
cells; and the one mechanism is Backus's metacomposition (Sec. 13.3.2):

  (ρ⟨x₁, …, xₙ⟩):y = (ρ x₁):⟨⟨x₁, …, xₙ⟩, y⟩

so a constraint, a rule or a view is an object whose first element names its kind, and applying it is applying the
kind's definition, a cell of D, to the object and the operand.

The metaschema is itself a schema: its fact types say what a fact type, a role, a player, a position and a uniqueness
constraint are, and its population is the description of itself. Reading a schema off a population (reflect) and
describing a schema as a population (describe) are inverse on it.

Proved.
  rho_meta: applying a sequence is applying its head to the sequence and the operand (eq. 1 of the paper).
  seed_describe: describing the metaschema gives its population; seed_reflect: reading the metaschema off its
    population gives the metaschema. So the seed is a fixed point of describe ∘ reflect (seed_fixed).
  seed_valid: the seed's population satisfies the seed's own uniqueness constraints, evaluated by ρ over the
    constraint objects the seed describes: the metaschema is a model of itself.
  validate_rho: validating any population against any schema's uniqueness constraints by ρ is the direct definition.
-/
namespace Core

/-- An object: an atom, or a sequence of objects. -/
inductive Obj where
  | a (s : String)
  | n (k : Nat)
  | q (xs : List Obj)
deriving Repr, Inhabited

/-- A fact: its fact type and the values of its roles, in order. -/
abbrev Fact := String × List String

/-- A fact as an object: ⟨fact type, v₁, …, vₙ⟩. -/
def Fact.obj (f : Fact) : Obj := .q (.a f.1 :: f.2.map .a)

/-- A population as an object: the sequence of its facts. -/
def popObj (P : List Fact) : Obj := .q (P.map Fact.obj)

/-- An atom's text. -/
def Obj.atom? : Obj → Option String
  | .a s => some s
  | _ => none

/-- A number. -/
def Obj.num? : Obj → Option Nat
  | .n k => some k
  | _ => none

/-- An object read back as a fact. -/
def Obj.fact? : Obj → Option Fact
  | .q (.a ft :: vs) => vs.mapM Obj.atom? |>.map (ft, ·)
  | _ => none

@[simp] theorem mapM_atoms (vs : List String) : vs.mapM (Obj.atom? ∘ Obj.a) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, Obj.atom?, ih]

@[simp] theorem mapM_nums (ks : List Nat) : ks.mapM (Obj.num? ∘ Obj.n) = some ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [List.mapM_cons, Obj.num?, ih]

/-- An object read back as a population. -/
def Obj.pop? : Obj → Option (List Fact)
  | .q xs => xs.mapM Obj.fact?
  | _ => none

theorem fact_obj (f : Fact) : f.obj.fact? = some f := by
  obtain ⟨ft, vs⟩ := f
  simp [Fact.obj, Obj.fact?]

theorem pop_obj (P : List Fact) : (popObj P).pop? = some P := by
  simp only [popObj, Obj.pop?]
  induction P with
  | nil => rfl
  | cons f P ih => simp [List.mapM_cons, fact_obj, ih]

/-! ## ρ by metacomposition -/

/-- A kind's meaning: what applying a controlling operator does to ⟨the object, the operand⟩. A definition cell holds
one. The kinds are few and fixed by the metaschema; everything else is an object of a kind. -/
abbrev Kind := Obj → Option Obj

/-- The state: cells, each a name and the meaning of the kind it names. -/
abbrev D := List (String × Kind)

def find (d : D) (n : String) : Option Kind := (d.find? (·.1 == n)).map (·.2)

/-- ρ: an atom is the kind its cell holds, applied to the operand; a sequence is metacomposed, its head applied to
⟨the sequence, the operand⟩. An atom no cell holds, or an empty sequence, is ⊥ (none). -/
def rho (d : D) : Obj → Obj → Option Obj
  | .a n, y => (find d n).bind (· y)
  | .q (h :: rest), y => match h with
    | .a n => (find d n).bind (· (.q [.q (h :: rest), y]))
    | _ => none
  | .q [], _ => none
  | .n _, _ => none

/-- Eq. (1) of the paper: applying a sequence whose head is an atom is applying the head to the sequence and the
operand. -/
theorem rho_meta (d : D) (n : String) (rest : List Obj) (y : Obj) :
    rho d (.q (.a n :: rest)) y = rho d (.a n) (.q [.q (.a n :: rest), y]) := rfl

/-! ## Schemas, and the metaschema as one -/

/-- A fact type: its name and its roles, each a role name and the object type that plays it, in position order. -/
structure FT where
  name : String
  roles : List (String × String)
deriving DecidableEq, Repr

/-- A uniqueness constraint: its name, the fact type, and the roles it spans. -/
structure UC where
  name : String
  ft : String
  roles : List String
deriving DecidableEq, Repr

structure Schema where
  fts : List FT
  ucs : List UC
deriving DecidableEq, Repr

/-- The metaschema's own fact type names. -/
def hasRole := "FactTypeHasRole"
def playedBy := "RoleIsPlayedByObjectType"
def atPos := "RoleHasPosition"
def spansFT := "UniquenessIsOverFactType"
def spans := "UniquenessSpansRole"

/-- Describe a schema as a population of the metaschema's fact types. -/
def describe (s : Schema) : List Fact :=
  (s.fts.flatMap fun f => (f.roles.zipIdx).flatMap fun ((r, ot), i) =>
    [(hasRole, [f.name, r]), (playedBy, [r, ot]), (atPos, [r, toString i])]) ++
  (s.ucs.flatMap fun u => (spansFT, [u.name, u.ft]) :: u.roles.map fun r => (spans, [u.name, r]))

/-- The facts of one fact type. -/
def ofType (P : List Fact) (ft : String) : List (List String) := (P.filter (·.1 == ft)).map (·.2)

/-- Read a schema off a population: each fact type with its roles in the order said, each uniqueness with its roles. -/
def reflect (P : List Fact) : Schema :=
  let roleRows := ofType P hasRole
  let ftNames := (roleRows.filterMap List.head?).eraseDups
  let player (r : String) := ((ofType P playedBy).find? (·.head? == some r)).bind (·[1]?) |>.getD ""
  let fts := ftNames.map fun n =>
    ⟨n, (roleRows.filter (·.head? == some n)).filterMap (·[1]?) |>.map fun r => (r, player r)⟩
  let ucNames := ((ofType P spansFT).filterMap List.head?).eraseDups
  let ucs := ucNames.map fun u =>
    ⟨u, ((ofType P spansFT).find? (·.head? == some u)).bind (·[1]?) |>.getD "",
      (ofType P spans).filter (·.head? == some u) |>.filterMap (·[1]?)⟩
  ⟨fts, ucs⟩

/-- The metaschema: what a fact type, a role, a player, a position and a uniqueness constraint are, with the
uniqueness constraints that make each role belong to one fact type, have one player and one position, and each
uniqueness constraint be over one fact type. -/
def metaSchema : Schema where
  fts := [
    ⟨hasRole, [("FactTypeHasRole.ft", "Fact Type"), ("FactTypeHasRole.role", "Role")]⟩,
    ⟨playedBy, [("RoleIsPlayedByObjectType.role", "Role"), ("RoleIsPlayedByObjectType.ot", "Object Type")]⟩,
    ⟨atPos, [("RoleHasPosition.role", "Role"), ("RoleHasPosition.pos", "Position")]⟩,
    ⟨spansFT, [("UniquenessIsOverFactType.uc", "Uniqueness"), ("UniquenessIsOverFactType.ft", "Fact Type")]⟩,
    ⟨spans, [("UniquenessSpansRole.uc", "Uniqueness"), ("UniquenessSpansRole.role", "Role")]⟩]
  ucs := [
    ⟨"each-role-of-one-fact-type", hasRole, ["FactTypeHasRole.role"]⟩,
    ⟨"each-role-one-player", playedBy, ["RoleIsPlayedByObjectType.role"]⟩,
    ⟨"each-role-one-position", atPos, ["RoleHasPosition.role"]⟩,
    ⟨"each-uniqueness-one-fact-type", spansFT, ["UniquenessIsOverFactType.uc"]⟩]

/-- The seed: the metaschema's description of itself. -/
def seed : List Fact := describe metaSchema

/-- Describing the metaschema gives the seed. -/
theorem seed_describe : describe metaSchema = seed := rfl

/-- Reading the metaschema off the seed gives the metaschema. -/
theorem seed_reflect : reflect seed = metaSchema := by decide

/-- The seed is a fixed point of describe ∘ reflect. -/
theorem seed_fixed : describe (reflect seed) = seed := by rw [seed_reflect]; rfl

/-! ## Uniqueness by ρ -/

/-- The positions a uniqueness constraint spans, in its fact type. -/
def positions (s : Schema) (u : UC) : List Nat :=
  match s.fts.find? (·.name == u.ft) with
  | none => []
  | some f => (f.roles.zipIdx).filterMap fun ((r, _), i) => if u.roles.contains r then some i else none

/-- The violations of a uniqueness constraint: each pair of distinct facts of its fact type that agree on every
position it spans. -/
def ucViolations (P : List Fact) (ft : String) (ks : List Nat) : List (List String × List String) :=
  let rows := ofType P ft
  rows.flatMap fun x => rows.filterMap fun y =>
    if x ≠ y && ks.all (fun k => x[k]? == y[k]?) then some (x, y) else none

/-- A uniqueness constraint as an object: ⟨UC, fact type, the spanned positions⟩. -/
def ucObj (ft : String) (ks : List Nat) : Obj := .q [.a "UC", .a ft, .q (ks.map .n)]

/-- The kind UC: given ⟨⟨UC, ft, ks⟩, population⟩, the violations as a sequence of pairs of facts. -/
def ucKind : Kind := fun x => match x with
  | .q [.q [.a "UC", .a ft, .q ks], p] =>
    match p.pop?, ks.mapM Obj.num? with
    | some P, some ns => some (.q ((ucViolations P ft ns).map fun (a, b) => .q [.q (a.map .a), .q (b.map .a)]))
    | _, _ => none
  | _ => none

/-- The cells of the seed: the kind UC. -/
def dSeed : D := [("UC", ucKind)]

/-- The violations of every uniqueness constraint of a schema over a population, each by ρ. -/
def validate (s : Schema) (P : List Fact) : List (Option Obj) :=
  s.ucs.map fun u => rho dSeed (ucObj u.ft (positions s u)) (popObj P)

/-- Validation by ρ is the direct definition. -/
theorem validate_rho (s : Schema) (P : List Fact) :
    validate s P = s.ucs.map fun u =>
      some (.q ((ucViolations P u.ft (positions s u)).map fun (a, b) => .q [.q (a.map .a), .q (b.map .a)])) := by
  simp only [validate]
  apply List.map_congr_left
  intro u _
  simp [ucObj, rho, find, dSeed, ucKind, pop_obj]

/-- The seed has no violation of any of its own uniqueness constraints. -/
theorem seed_no_violations :
    metaSchema.ucs.map (fun u => ucViolations seed u.ft (positions metaSchema u)) = metaSchema.ucs.map fun _ => [] := by
  decide

/-- The seed satisfies its own uniqueness constraints, evaluated by ρ: every one answers no violation. -/
theorem seed_valid : validate metaSchema seed = metaSchema.ucs.map fun _ => some (.q []) := by
  rw [validate_rho]
  have h := seed_no_violations
  simp only [List.map_inj_left] at h ⊢
  intro u hu
  rw [h u hu]
  rfl

end Core
