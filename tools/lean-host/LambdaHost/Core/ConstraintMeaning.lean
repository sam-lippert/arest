import LambdaHost.Core.RoleVerbalization
import LambdaHost.SemanticRoundTrip

/-!
The internal uniqueness and mandatory constraints of a FORML design.
The reference side reads the quantifier, noun list and bound positions
of a sentence. The compiler side uses the same projections as schemaOf.
Their observations include both the precise roles and the predicate on
all populations. Agreement on an empty or already valid store is insufficient.
-/
namespace Core.ConstraintMeaning
open Verbalization (Segmenter Tok Words BReading Quant parse verbalize wf)
open RoleVerbalization (Players Projections project project_eq)

abbrev Statement := Verbalization.Obj
abbrev Population := List Fact

/-- Two facts of the same type with the same players in every spanned
role are one fact. Missing values never count as a pair of players. -/
def unique (P : Population) (k : String) (js : List Nat) : Prop :=
  ∀ a b, (k, a) ∈ P → (k, b) ∈ P →
    (∀ i ∈ js, ∃ v, a[i]? = some v ∧ b[i]? = some v) → a = b

/-- The domain of a mandatory role consists of players of the participating
roles. A player can witness participation in several of them. -/
def required (P : Population) (ps : Players) (k : String) (j : Nat) : Prop :=
  ∀ v, (∃ p ∈ ps, ∃ r, (p.1, r) ∈ P ∧ r[p.2]? = some v) →
    ∃ t, (k, t) ∈ P ∧ t[j]? = some v

def holds (c : Projections) (P : Population) : Prop :=
  (∀ u ∈ c.1, unique P u.1 u.2) ∧ (∀ m ∈ c.2, required P m.1 m.2.1 m.2.2)

/-- The domain used in the independent reading agrees with a direct
quantification over asserted facts, their roles, and subtype membership. -/
def participants (os : List Statement) :=
  playedAllIn (roleTableAll (Join.subPairs os) (namedOf os) os)

theorem domain (os : List Statement) (a : Words) (k : String) (j : Nat) :
    (k,j) ∈ participants os a ↔ ∃ r, (Verbalization.Obj.factType r false ∈ os ∨
      ∃ alts, Verbalization.Obj.readings r alts false ∈ os) ∧
      ftKey os r = some k ∧ j < (Join.nounsOf r).length ∧
      Join.isSubOf (Join.subPairs os) (Join.subPairs os).length (nounAt r j) a = true := by
  rw [participants, playedAllIn_eq]
  exact mem_playedAll

def schema (c : Projections) : CSchema where
  ucs := c.1
  mcs := c.2
  rules := []

theorem unique_iff (P : Population) (k : String) (js : List Nat) :
    unique P k js ↔ (ucSpec P k js).isEmpty = true := by
  rw [ucSpec_nil]
  constructor
  · intro h a ha b hb
    apply Bool.eq_false_iff.mpr
    intro clash
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at clash
    obtain ⟨hne, same⟩ := clash
    apply hne
    apply h a b ha hb
    intro i hi
    obtain ⟨someV, eq⟩ := same i hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp someV
    exact ⟨v, hv, eq.symm.trans hv⟩
  · intro h a b ha hb same
    apply Classical.byContradiction
    intro ne
    have clash := h a ha b hb
    rw [Bool.eq_false_iff] at clash
    apply clash
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq]
    refine ⟨ne, fun i hi => ?_⟩
    obtain ⟨v, hv, hw⟩ := same i hi
    exact ⟨by simp [hv], hv.trans hw.symm⟩

theorem required_iff (P : Population) (ps : Players) (k : String) (j : Nat) :
    required P ps k j ↔ (mcSpec P ps k j).isEmpty = true := by
  rw [mcSpec_nil]
  exact ⟨fun h p hp r hr v hv => h v ⟨p, hp, r, hr, hv⟩,
    fun h v ⟨p, hp, r, hr, hv⟩ => h p hp r hr v hv⟩

theorem equivalent (c : Projections) (P : Population) :
    holds c P ↔ validSpec (schema c) P = true := by
  simp only [holds, unique_iff, required_iff, validSpec, schema,
    Bool.and_eq_true, List.all_eq_true, List.not_mem_nil, false_implies, implies_true, and_true]

/-- The rest of a real application still has its membership tests, external
keys and subset checks. None is silently promoted to an internal key. -/
theorem valid_iff (s : CSchema) (P : Population) :
    validSpec s P = true ↔ holds (s.ucs, s.mcs) P ∧
      validSpec { s with ucs := [], mcs := [] } P = true := by
  simp only [validSpec, holds, unique_iff, required_iff, Bool.and_eq_true,
    List.all_eq_true, List.not_mem_nil, false_implies, implies_true, true_and, and_assoc]

private def empty : Projections := ([], [])

/-- Read the two independent requirements of "exactly one". Classification
is subject to the same participation rule as any other fact type.
A fact that is a thing may have nothing said of it, and then its links
require nothing of any population (nest).
Frequencies stronger than these quantifiers need a different interpretation. -/
private def quantified (players : Players) (nest : Bool) (k : String) (j : Nat) :
    Quant → Option Projections
  | .atMostOne | .atMost 1 | .between 0 1 => some ([(k, [j])], [])
  | .some | .atLeastOne | .atLeast 1 =>
    if players.isEmpty then none else some ([], [(players, k, j)])
  | .exactlyOne | .between 1 1 =>
    if players.isEmpty then (if nest then some ([(k, [j])], []) else none) else some ([(k, [j])], [(players, k, j)])
  | _ => none

/-- A primary position for each spoken role, including the two occurrences
of a repeated noun. Alternate readings use their declared permutation. -/
private def positions (r : BReading) (perm : Option (List Nat × List Nat)) :=
  (perm.map Prod.fst).getD (List.range (Join.nounsOf r).length)

/-- An all-role combination counts repeated nouns with multiplicity.
A partial list names each of its nouns as often as the reading has it, and selects all the roles of those nouns. -/
private def combination (r : BReading) (ns : List Words) (ps : List Nat) : Option (List Nat) := do
  let nouns := Join.nounsOf r
  guard (2 ≤ ns.length)
  if !ns.isPerm nouns then
    guard (ns.all fun n => nouns.count n == ns.count n)
  let picked := (nouns.zip ps).filterMap fun (n,i) => if ns.contains n then some i else none
  guard (picked.length == ns.length)
  return picked.mergeSort

private structure Index where
  names : Named
  alternates : List (BReading × BReading)
  roles : List (List Words × String × Nat)
  nests : List Words

/-- Materialize the design once per traversal. Partial application alone
can leave the entire role-table construction inside the filter. -/
@[noinline] private def index (os : List Statement) : Index :=
  let ds := namedOf os
  ⟨ds, altsOf os, roleTableAll (Join.subPairs os) ds os, os.filterMap fun | .objectifies n _ => some n | _ => none⟩

private def actual (d : Index) (o : Statement) : Projections :=
  (ucOfD d.names d.alternates o, mcOfD d.names d.alternates (playedAllIn d.roles) o)

/-- Determine the requested projections before consulting the compiler.
The name resolution and asserted role population are the design's own.
External keys have no internal projection and must identify a join.
Sentences outside this family must have neither projection. -/
private def expected (d : Index) : Statement → Option Projections :=
  let resolve := resolveIn d.names d.alternates
  let players := playedAllIn d.roles
  fun o => do
    match o with
    | .quantified q a p adj b tail =>
      let r := qReading a p adj b tail
      let (k,perm) ← resolve r
      let j ← (positions r perm).head?
      quantified (players a) (d.nests.contains a) k j q
    -- "Each Role has some Position in some Reading" has one clause.
    -- Only a genuine choice of clauses needs a disjunctive test.
    | .disj true x [atom] =>
      let (k,perm) ← resolve atom.r
      let j ← (positions atom.r perm).head?
      guard (atom.r.head == x && atom.ts.length == (Join.nounsOf atom.r).length)
      guard (atom.ts.drop 1 |>.all fun t => t.q == .some || t.q == .quant .some)
      quantified (players x) (d.nests.contains x) k j .some
    | .combination ns r =>
      let (k,perm) ← resolve r
      let ks ← combination r ns (positions r perm)
      return ([(k,ks)], [])
    | .forEach _ _ atom =>
      let some (k,perm) := resolve atom.r
        | if (xucOfIn resolve o).isEmpty then none else some empty
      let ps := positions atom.r perm
      let terms := atom.ts.zip ps
      guard (atom.ts.length == ps.length)
      let bound := terms.filterMap fun (t,j) => if t.q == .that then some j else none
      let [term] := terms.filter (fun t => t.1.q != .that) | none
      let q ← match term.1.q with
        | .quant q => some q
        | .some => some Quant.some
        | _ => none
      match bound with
      | [j] =>
        let noun ← (Join.nounsOf atom.r)[ps.idxOf j]?
        quantified (players noun) (d.nests.contains noun) k j q
      | _ :: _ :: _ =>
        guard (q == .atMostOne || q == .atMost 1 || q == .between 0 1)
        return ([(k,bound.mergeSort)], [])
      | [] => none
    | _ => return empty

def reference (os : List Statement) := expected (index os)

/-- Obligatory sentences contribute no constraints to ordinary validation.
Check their bodies separately in the same vocabulary. -/
def examined (os : List Statement) := os ++ os.flatMap obliged

/-- Check every normalized object, including the ones contributing no
constraint. Missing, additional, reordered or changed projections fail. -/
@[noinline] private def inspectIn (S : Segmenter) (d : Index) (rows : List Statement) : List Statement :=
  rows.filter fun o => !(wf S o && expected d o == some (actual d o))

def inspect (S : Segmenter) (os : List Statement) : List Statement :=
  inspectIn S (index os) (examined os)

theorem checked (S : Segmenter) (os : List Statement) :
    inspect S os = [] ↔ ∀ o ∈ examined os, wf S o = true ∧
      reference os o = some (ucOf os o, mcOf os o) := by
  change (List.filter (fun o => !(wf S o && reference os o == some (project os o))) (examined os) = []) ↔ _
  simp [List.filter_eq_nil_iff, project_eq]

def admitted (S : Segmenter) (os : List Statement) (ts : List Tok) : Prop :=
  ∃ o ∈ os, parse S ts = some o ∧ reference os o ≠ some empty

def covered (os : List Statement) (c : Projections) : Prop :=
  c ≠ empty ∧ ∃ o ∈ os, reference os o = some c

def read (S : Segmenter) (os : List Statement) (ts : List Tok) : Option Projections :=
  (parse S ts).map (project os)

/-- Several authored sentences may have one meaning. Choose the first
of those readings as the canonical one without inventing an inverse. -/
@[noinline] private def sayIn (d : Index) (os : List Statement) (c : Projections) : List Tok :=
  ((os.find? fun o => expected d o == some c).map verbalize).getD []

def say (os : List Statement) (c : Projections) : List Tok := sayIn (index os) os c

def source (S : Segmenter) (os : List Statement) (ts : List Tok) :=
  ((parse S ts).bind (reference os)).map fun c => (c, holds c)

def target (c : Projections) := some (c, fun P => validSpec (schema c) P = true)

theorem roundTrip (S : Segmenter) (os : List Statement) (h : inspect S os = []) :
    Verbalization.SemanticRoundTrip (read S os) (say os) (admitted S os) (covered os)
      (source S os) target := by
  have ok (o : Statement) (ho : o ∈ os) : wf S o = true ∧ reference os o = some (project os o) := by
    rw [project_eq]
    exact (checked S os).mp h o (List.mem_append_left _ ho)
  constructor
  · rintro ts ⟨o, ho, hp, hn⟩
    have he := (ok o ho).2
    refine ⟨project os o, by rw [read, hp, Option.map_some], ⟨?_, o, ho, he⟩, ?_⟩
    · exact fun e => hn (e ▸ he)
    · rw [source, hp, Option.bind_some, he, Option.map_some, target]
      exact congrArg (fun f => some (project os o, f)) (funext fun P => propext (equivalent _ P))
  · rintro c ⟨hne, o, ho, hr⟩
    simp only [say, sayIn]
    cases hf : os.find? (fun x => expected (index os) x == some c) with
    | none =>
      have no := List.find?_eq_none.mp hf o ho
      change ¬(reference os o == some c) = true at no
      simp [hr] at no
    | some x =>
      have hx := List.mem_of_find?_eq_some hf
      have eq := beq_iff_eq.mp (List.find?_some (p := fun x => reference os x == some c) hf)
      have hp := Verbalization.parse_verbalize S x (ok x hx).1
      have hc := Option.some.inj ((ok x hx).2.symm.trans eq)
      exact ⟨⟨x, hx, hp, fun h0 => hne (Option.some.inj (eq.symm.trans h0))⟩,
        by simp only [Option.map_some, Option.getD_some, read, hp, hc]⟩

/-- Checking individual statements covers the entire compiler output.
Flat mapping keeps every occurrence in source order. -/
@[noinline] private def collectIn (d : Index) (rows : List Statement) : Projections :=
  let cs := rows.filterMap (expected d)
  (cs.flatMap Prod.fst, cs.flatMap Prod.snd)

def collect (os : List Statement) (rows : List Statement := os) : Projections :=
  collectIn (index os) rows

private theorem collection (S : Segmenter) (os : List Statement) (h : inspect S os = [])
    (rows : List Statement) (sub : rows ⊆ examined os) :
    collect os rows = (rows.flatMap (ucOf os), rows.flatMap (mcOf os)) := by
  have eq (xs : List Statement) (inside : xs ⊆ examined os) :
      xs.filterMap (reference os) = xs.map (fun o => (ucOf os o, mcOf os o)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := ((checked S os).mp h a (inside List.mem_cons_self)).2
      simp only [List.filterMap_cons, ha, List.map_cons, ih (fun _ hx => inside (List.mem_cons_of_mem _ hx))]
  have he : rows.filterMap (expected (index os)) = _ := eq rows sub
  simp [collect, collectIn, he, List.flatMap_map]

theorem allRoles (S : Segmenter) (os : List Statement) (h : inspect S os = []) :
    collect os = ((schemaOfFast os).ucs, (schemaOfFast os).mcs) := by
  rw [schemaOfFast_eq]
  exact collection S os h os (fun _ hx => List.mem_append_left _ hx)

theorem warnings (S : Segmenter) (os : List Statement) (h : inspect S os = []) :
    collect os (os.flatMap obliged) = ((deonticOf os).ucs, (deonticOf os).mcs) := by
  exact collection S os h _ (fun _ hx => List.mem_append_right _ hx)

theorem allPopulations (S : Segmenter) (os : List Statement) (h : inspect S os = []) (P : Population) :
    validSpec (schemaOfFast os) P = true ↔ holds (collect os) P ∧
      validSpec { schemaOfFast os with ucs := [], mcs := [] } P = true := by
  rw [allRoles S os h]
  exact valid_iff _ _

theorem warningPopulations (S : Segmenter) (os : List Statement) (h : inspect S os = []) (P : Population) :
    validSpec (deonticOf os) P = true ↔ holds (collect os (os.flatMap obliged)) P ∧
      validSpec { deonticOf os with ucs := [], mcs := [] } P = true := by
  rw [warnings S os h]
  exact valid_iff _ _

structure Correct : Prop where
  participant : ∀ os a k j, (k,j) ∈ participants os a ↔ ∃ r,
    (Verbalization.Obj.factType r false ∈ os ∨ ∃ alts, Verbalization.Obj.readings r alts false ∈ os) ∧
    ftKey os r = some k ∧ j < (Join.nounsOf r).length ∧
    Join.isSubOf (Join.subPairs os) (Join.subPairs os).length (nounAt r j) a = true
  exactProjections : ∀ S os, inspect S os = [] ↔ ∀ o ∈ examined os, wf S o = true ∧
    reference os o = some (ucOf os o, mcOf os o)
  correspondence : ∀ S os, inspect S os = [] →
    Verbalization.SemanticRoundTrip (read S os) (say os) (admitted S os) (covered os)
      (source S os) target
  complete : ∀ S os, inspect S os = [] →
    collect os = ((schemaOfFast os).ucs, (schemaOfFast os).mcs)
  populations : ∀ S os, inspect S os = [] → ∀ P,
    validSpec (schemaOfFast os) P = true ↔ holds (collect os) P ∧
      validSpec { schemaOfFast os with ucs := [], mcs := [] } P = true
  obligations : ∀ S os, inspect S os = [] → ∀ P,
    validSpec (deonticOf os) P = true ↔ holds (collect os (os.flatMap obliged)) P ∧
      validSpec { deonticOf os with ucs := [], mcs := [] } P = true

theorem correct : Correct := ⟨domain, checked, roundTrip, allRoles, allPopulations, warningPopulations⟩

section
open Verbalization (bin vocabulary)

-- metamodel/core.md. Object Type plays Role. The obligation on the
-- first role and the alethic constraint on the second stay separate.
private def plays := bin ["Object", "Type"] ["plays"] ["Role"]
private def objectTypes := vocabulary [["Object", "Type"], ["Role"]]
private def roles : List Statement :=
  [.factType plays false,
   .deontic .obligatory (.quantified .some ["Object", "Type"] ["plays"] [] ["Role"] []),
   .forEach [] ["Role"] ⟨plays, [{q := .quant .exactlyOne}, {q := .that}]⟩]

#guard inspect objectTypes roles == []
#guard collect roles == ([("ObjectTypePlaysRole",[1])], [([("ObjectTypePlaysRole",1)],"ObjectTypePlaysRole",1)])
#guard collect roles (roles.flatMap obliged) == ([], [([("ObjectTypePlaysRole",0)],"ObjectTypePlaysRole",0)])
#guard !validSpec (schema (collect roles))
  [("ObjectTypePlaysRole", ["A","r"]), ("ObjectTypePlaysRole", ["B","r"])]
#guard validSpec (schema (collect roles))
  [("ObjectTypePlaysRole", ["A","r"]), ("ObjectTypePlaysRole", ["A","s"])]

-- The two bindings constrain different pairs of primary roles. The
-- same key read from the alternate must use those primary positions.
private def position : BReading :=
  ⟨["Role"], [(["has"], [], ["Position"]), (["in"], [], ["Reading"])], []⟩
private def atPosition : BReading :=
  ⟨["Reading"], [(["has"], [], ["Role"]), (["at"], [], ["Position"])], []⟩
private def order : List Statement :=
  [.readings position [atPosition] false,
   .combination [["Reading"], ["Position"]] position,
   .combination [["Role"], ["Reading"]] position,
   .combination [["Reading"], ["Position"]] atPosition]
#guard inspect (vocabulary [["Role"], ["Reading"], ["Position"]]) order == []
#guard (collect order).1.map Prod.snd == [[1,2], [0,2], [1,2]]

-- Each Role has some Position in some Reading. The alternate names
-- the third role of the same fact type as its subject.
private def participation (r : BReading) : Statement :=
  .disj true r.head [⟨r, [{}, {q := .quant .some}, {q := .quant .some}]⟩]
private def positioned := order ++
  [.factType plays false, participation position, participation atPosition]
#guard inspect (vocabulary [["Object", "Type"], ["Role"], ["Reading"], ["Position"]]) positioned == []
#guard (collect positioned).2.map Prod.snd ==
  [("RoleHasPositionInReading", 0), ("RoleHasPositionInReading", 2)]
#guard !validSpec (schema (collect positioned)) [("ObjectTypePlaysRole", ["A", "r"])]
#guard validSpec (schema (collect positioned))
  [("ObjectTypePlaysRole", ["A", "r"]), ("RoleHasPositionInReading", ["r", "1", "read"])]

-- Multiple alternatives must not become separate mandatory roles.
private def alternative := bin ["Object", "Type"] ["owns"] ["Role"]
private def eitherRole : List Statement :=
  [.factType plays false, .factType alternative false,
   .disj true plays.head [⟨plays, [{}, {q := .quant .some}]⟩, ⟨alternative, [{}, {q := .quant .some}]⟩]]
#guard inspect objectTypes eitherRole == []
#guard collect eitherRole == empty

-- Each Object Type Instance is instance of some Object Type. A value
-- alone does not classify the instance. More than one type is legal.
private def valueReading := bin Join.instanceNoun ["has"] ["Value"]
private def classification : List Statement :=
  [.factType valueReading false,
   .factType (bin Join.instanceNoun ["is", "instance", "of"] ["Object", "Type"]) false,
   .quantified .some Join.instanceNoun ["is", "instance", "of"] [] ["Object", "Type"] []]
#guard inspect (vocabulary [Join.instanceNoun, ["Object", "Type"], ["Value"]]) classification == []
private def valueFact := (ftKeyIn (namedOf classification) valueReading).getD ""
#guard valueFact != ""
#guard !validSpec (schema (collect classification)) [(valueFact, ["i", "v"])]
#guard validSpec (schema (collect classification))
  [(valueFact, ["i", "v"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["i", "Dog"]),
   ("ObjectTypeInstanceIsInstanceOfObjectType", ["i", "Animal"])]

-- A grammatical constraint on an undeclared reading must not turn into
-- an empty pair of projections. A stronger bound cannot become "some".
private def unknown : Statement := .quantified .atMostOne ["Object", "Type"] ["owns"] [] ["Role"] []
private def two : Statement := .quantified (.atLeast 2) ["Object", "Type"] ["plays"] [] ["Role"] []
#guard inspect objectTypes (roles ++ [unknown, two]) == [unknown, two]

end

end Core.ConstraintMeaning
