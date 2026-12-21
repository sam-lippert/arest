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
  bootstrap_perm, seed_boot: every enumeration of the same facts gives the same bootstrap verdict.
  seed_reflect: reading the metaschema off its population gives the metaschema, and the seed is a fixed point of
    describe ∘ reflect (seed_fixed).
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
  primary : String
  alts : List (String × List String)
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

/-- The seed vocabulary uses the names RMAP gives the primary readings in metamodel/core.md.
ConstraintSpan is the objectification of "Constraint spans Role". -/
def hasRole := "FactTypeHasRole"
def playedBy := "ObjectTypePlaysRole"
def atPos := "RoleHasPositionInReading"
def hasReading := "FactTypeHasReading"
def isPrimary := "ReadingIsPrimary"
def spans := "ConstraintSpan"
def classified := "ConstraintIsOfConstraintType"
def modality := "ConstraintHasModalityOfModalityType"

/-- A seed reading's ordered role identities. Positions in a reading count from one. -/
def placement (r : String) (rs : List String) : List Fact :=
  rs.mapIdx fun i x => (atPos, [x, toString (i + 1), r])

/-- The elementary facts of this projection. The two positions of a role in different
readings can differ. A uniqueness always names the role itself. -/
def describe (s : Schema) : List Fact :=
  (s.fts.flatMap fun f =>
    [(hasReading, [f.name, f.primary]), (isPrimary, [f.primary])] ++
    (f.roles.flatMap fun (r, ot) => [(hasRole, [f.name, r]), (playedBy, [ot, r])]) ++
    placement f.primary (f.roles.map Prod.fst) ++
    f.alts.flatMap fun (r, rs) => (hasReading, [f.name, r]) :: placement r rs) ++
  (s.ucs.flatMap fun u => [(classified, [u.name, "UC"]), (modality, [u.name, "Alethic"])] ++
    u.roles.map fun r => (spans, [u.name, r]))

/-- The facts of one fact type. -/
def ofType (P : List Fact) (ft : String) : List (List String) := (P.filter (·.1 == ft)).map (·.2)

/-- Only a serialization of the seed's relations. This order never determines the
position of an argument in a fact. -/
private def beforeRow (a b : Fact) : Prop := a.1 :: a.2 ≤ b.1 :: b.2
private instance (a b : Fact) : Decidable (beforeRow a b) := inferInstanceAs (Decidable (a.1 :: a.2 ≤ b.1 :: b.2))

private def putRow (a : Fact) : List Fact → List Fact
  | [] => [a]
  | b :: l => if beforeRow a b then a :: b :: l else b :: putRow a l

private theorem putRow_comm (a b : Fact) (l : List Fact) :
    putRow a (putRow b l) = putRow b (putRow a l) := by
  have tie (h : beforeRow a b) (g : beforeRow b a) : a = b :=
    Prod.ext (List.cons.inj (List.le_antisymm h g)).1 (List.cons.inj (List.le_antisymm h g)).2
  have total : beforeRow a b ∨ beforeRow b a := List.le_total _ _
  induction l with
  | nil =>
    simp only [putRow]
    split <;> split
    · rename_i h g; rw [tie h g]
    · rfl
    · rfl
    · rcases total with h|h <;> contradiction
  | cons x xs ih =>
    by_cases ax : beforeRow a x <;> by_cases bx : beforeRow b x
    · simp only [putRow, ite_eq_left ax, ite_eq_left bx]
      split <;> split
      · rename_i h g; rw [tie h g]
      · rfl
      · rfl
      · rcases total with h|h <;> contradiction
    · have ba : ¬ beforeRow b a := fun h => bx (List.le_trans h ax)
      simp only [putRow, ite_eq_left ax, ite_eq_right bx, ite_eq_right ba]
    · have ab : ¬ beforeRow a b := fun h => ax (List.le_trans h bx)
      simp only [putRow, ite_eq_left bx, ite_eq_right ax, ite_eq_right ab]
    · simp only [putRow, ite_eq_right ax, ite_eq_right bx, ih]

private theorem canonical_perm {P Q : List Fact} (h : P.Perm Q) :
    P.foldr putRow [] = Q.foldr putRow [] := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap a b l => exact putRow_comm b a _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def canonical (P : List Fact) := P.foldr putRow []

def seedPlayer (players : List (List String)) (r : String) : String :=
  ((players.find? (·[1]? == some r)).bind List.head?).getD ""

def seedOrder (pos : List (List String)) (ids : List String) (rd : String) : List String :=
  (List.range ids.length).filterMap fun i =>
    pos.findSome? fun row => match row with
      | [r, p, d] => if d == rd && p == toString (i + 1) && ids.contains r then some r else none
      | _ => none

/-- Read role players and constraint spans by identity. Resolve the argument vector only
through the positions in the primary reading. Validation of the projection is in bootstrap. -/
def assembleSeed (members primary readings roleSpans classes modes : List (List String))
    (player : String → String) (order : List String → String → List String) : Schema :=
  let names := (members.filterMap List.head?).eraseDups
  let targets (rows : List (List String)) (k : String) :=
    rows.filterMap fun r => if r.head? == some k then r[1]? else none
  let fts := names.map fun k =>
    let ids := targets members k
    let rs := targets readings k
    let main := (rs.find? fun r => primary.contains [r]).getD ""
    let alts := (rs.filter (· != main)).map fun r => (r, order ids r)
    FT.mk k ((order ids main).map fun r => (r, player r)) main alts
  let ucs := classes.filterMap fun row => do
    let [u, "UC"] := row | none
    guard (modes.contains [u, "Alethic"])
    let ids := targets roleSpans u
    let f ← fts.find? fun f => !ids.isEmpty && ids.all (fun id => f.roles.any (·.1 == id))
    return UC.mk u f.name ((f.roles.map Prod.fst).filter ids.contains)
  ⟨fts, ucs⟩

def readSeedRows (members primary players pos readings roleSpans classes modes : List (List String)) :
    Schema :=
  assembleSeed members primary readings roleSpans classes modes (seedPlayer players) (seedOrder pos)

def reflect (P : List Fact) : Schema :=
  let rows := canonical P
  readSeedRows (ofType rows hasRole) (ofType rows isPrimary) (ofType rows playedBy)
    (ofType rows atPos) (ofType rows hasReading) (ofType rows spans)
    (ofType rows classified) (ofType rows modality)

theorem reflect_perm {P Q : List Fact} (h : P.Perm Q) : reflect P = reflect Q := by
  unfold reflect canonical
  rw [canonical_perm h]

/-- The primary roles of a compiled declaration, its internal uniqueness keys and the roles of
each alternate in its reading order. Indices in a compiled form count from zero. -/
structure SeedDecl where
  name : String
  players : List String
  keys : List (List Nat)
  alts : List (List Nat) := []
deriving Repr, DecidableEq

/-- Give each argument an identity once. All readings and constraints share those identities. -/
def seedProjection (ds : List SeedDecl) : Schema :=
  let role (n : String) (i : Nat) := n ++ "." ++ toString (i + 1)
  let fs := ds.map fun d =>
    FT.mk d.name (d.players.mapIdx fun i ot => (role d.name i, ot)) (d.name ++ ".primary")
      (d.alts.mapIdx fun i p => (d.name ++ ".alt." ++ toString (i+1), p.map (role d.name)))
  let us := ds.flatMap fun d =>
    d.keys.mapIdx fun i ks => UC.mk (d.name ++ ".uc." ++ toString (i+1)) d.name (ks.map (role d.name))
  ⟨fs, us⟩

/-- A checkable witness for the projection of core.md. The census independently projects
the declarations it parses and checks agreement. No application is supplied to reflect. -/
def metaSchema : Schema := seedProjection [
  ⟨modality, ["Constraint", "Modality Type"], [[0]], []⟩,
  ⟨classified, ["Constraint", "Constraint Type"], [[0]], []⟩,
  ⟨spans, ["Constraint", "Role"], [[0,1]], [[1,0]]⟩,
  ⟨hasReading, ["Fact Type", "Reading"], [[1]], []⟩,
  ⟨hasRole, ["Fact Type", "Role"], [[1]], []⟩,
  ⟨playedBy, ["Object Type", "Role"], [[1]], []⟩,
  ⟨isPrimary, ["Reading"], [], []⟩,
  ⟨atPos, ["Role", "Position", "Reading"], [[1,2],[0,2]], [[2,0,1]]⟩]

def seed : List Fact := describe metaSchema

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem seed_reflect : reflect seed = metaSchema := by decide +kernel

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

set_option maxHeartbeats 4000000 in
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

/-- The primary argument vector and each alternate enumerate the same roles exactly once.
The round trip below separately checks all the membership, player, position and constraint rows. -/
def completeSeed (s : Schema) : Bool :=
  !s.fts.isEmpty && decide (s.fts.map FT.name).Nodup &&
  decide (s.fts.flatMap (fun f => f.roles.map Prod.fst)).Nodup &&
  decide (s.fts.flatMap (fun f => f.primary :: f.alts.map Prod.fst)).Nodup &&
  decide (s.ucs.map UC.name).Nodup &&
  s.fts.all fun f => !f.name.isEmpty && !f.primary.isEmpty && !f.roles.isEmpty &&
    f.roles.all (fun (r, t) => !r.isEmpty && !t.isEmpty) &&
    f.alts.all (fun (r, rs) => !r.isEmpty && rs.isPerm (f.roles.map Prod.fst))

/-- Admit exactly a lossless, complete projection that satisfies its own uniqueness constraints.
The input is a population alone. Check the canonical description, whose rows are those of the input. -/
def bootstrap (P : List Fact) : Option Schema :=
  let s := reflect P
  if P.isPerm (describe s) && completeSeed s &&
      (validate s (describe s)).all (fun | some (.q []) => true | _ => false)
    then some s else none

theorem bootstrap_perm {P Q : List Fact} (h : P.Perm Q) : bootstrap P = bootstrap Q := by
  have hp (xs : List Fact) : P.isPerm xs = Q.isPerm xs := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isPerm_iff, List.isPerm_iff]
    exact ⟨h.symm.trans, h.trans⟩
  unfold bootstrap
  simp only [reflect_perm h, hp]

set_option maxHeartbeats 2000000 in
theorem seed_boot {P : List Fact} (h : P.Perm seed) : bootstrap P = some metaSchema := by
  rw [bootstrap_perm h]
  unfold bootstrap
  simp only [seed_reflect]
  have good : completeSeed metaSchema = true := by decide
  have hp : seed.isPerm (describe metaSchema) = true := List.isPerm_iff.mpr (.refl _)
  have ok := seed_valid
  unfold seed at ok
  rw [good, hp, ok]
  simp

end Core
