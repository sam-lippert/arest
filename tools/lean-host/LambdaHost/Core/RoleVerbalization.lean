import LambdaHost.Core.Readings

/-!
ORM 2 Technical Report 2 §§2.1.2, 3.1.2, 3.3. Start at a role
of a compiled fact type. The constraint projections determine the quantifier.
A reading beginning with that role is preferred. If only the other end can
lead, use "For each ... that ..." instead. A choice is admitted only when
compiling it gives back both projections, including the mandatory population.
-/
namespace Core.RoleVerbalization
open Verbalization (BReading Quant Segmenter parse verbalize wf)
abbrev Players := List (String × Nat)
abbrev Projections := List (String × List Nat) × List (Players × String × Nat)

inductive Shape where
  | unique
  | mandatory (players : Players)
  | combined (players : Players)
deriving DecidableEq, Repr

def Shape.quant : Shape → Quant
  | .unique => .atMostOne
  | .mandatory _ => .some
  | .combined _ => .exactlyOne

def Shape.projections (k : String) (j : Nat) : Shape → Projections
  | .unique => ([(k, [j])], [])
  | .mandatory ps => ([], [(ps, k, j)])
  | .combined ps => ([(k, [j])], [(ps, k, j)])

/-- Never combine across roles. Several mandatory constraints can describe
one role. Each distinct player population gets its own obligation. -/
def shapes (c : Projections) (k : String) (j : Nat) : List Shape :=
  let unique := c.1.contains (k, [j])
  let ps := (c.2.filter fun m => m.2 == (k, j)).map Prod.fst
  if ps.isEmpty then if unique then [.unique] else []
  else ps.eraseDups.map (if unique then Shape.combined else Shape.mandatory)

def describes (c : Projections) (k : String) (j : Nat) : Shape → Prop
  | .unique => (k, [j]) ∈ c.1 ∧ ¬∃ ps, (ps, k, j) ∈ c.2
  | .mandatory ps => (k, [j]) ∉ c.1 ∧ (ps, k, j) ∈ c.2
  | .combined ps => (k, [j]) ∈ c.1 ∧ (ps, k, j) ∈ c.2

theorem selected (c : Projections) (k : String) (j : Nat) (s : Shape) :
    s ∈ shapes c k j ↔ describes c k j s := by
  let ps := (c.2.filter fun m => m.2 == (k, j)).map Prod.fst
  have mem (p : Players) : p ∈ ps ↔ (p, k, j) ∈ c.2 := by
    simp [ps, List.mem_map, Prod.exists]
  have none : ps.isEmpty = true ↔ ¬∃ p, (p, k, j) ∈ c.2 := by
    simp only [← mem, List.isEmpty_iff]
    cases ps <;> simp
  change (s ∈ if ps.isEmpty then if c.1.contains (k,[j]) then [.unique] else []
    else ps.eraseDups.map (if c.1.contains (k,[j]) then Shape.combined else Shape.mandatory)) ↔ _
  by_cases h : ps.isEmpty = true
  · have empty := none.mp h
    have no := not_exists.mp empty
    cases s <;> by_cases u : (k, [j]) ∈ c.1 <;> simp [describes, h, no, u]
  · have has := Classical.byContradiction (mt none.mpr h)
    cases s <;> by_cases u : (k, [j]) ∈ c.1 <;> simp [describes, h, has, u, mem]

/-- These are the same two components projected by schemaOf, indexed once
for a whole design as in schemaOfFast. -/
def project (objs : List Verbalization.Obj) : Verbalization.Obj → Projections :=
  let ds := namedOf objs
  let as := altsOf objs
  let uc := ucOfD ds as
  let mc := mcOfD ds as (playedAllIn (roleTableAll (Join.subPairs objs) ds objs))
  fun o => (uc o, mc o)

theorem project_eq (objs : List Verbalization.Obj) (o : Verbalization.Obj) :
    project objs o = (ucOf objs o, mcOf objs o) := by
  simp only [project, ucOfD_eq, playedAllIn_eq, mcOfD_eq]

/-- Both directions use the declared reading intact, including adjectives
and trailing text. No converse predicate is invented. -/
def form (q : Quant) (lead : Bool) (r : BReading) : Option Verbalization.Obj :=
  match r.mids with
  | [(p, adj, b)] =>
    if lead then some (.quantified q r.head p adj b r.tail)
    else
      -- "Each A ... some B" quantifies B. "For each B, some A ...
      -- that B" introduces A as a term in a bound atom.
      let binder : Verbalization.Q := if q == .some then .some else .quant q
      some (.forEach [] b ⟨r, [{q := binder}, {q := .that}]⟩)
  | _ :: _ :: _ =>
    if lead && q == .some then
      some (.disj true r.head [⟨r, {} :: r.mids.map (fun _ => {q := .quant .some})⟩])
    else none
  | [] => none

def candidates (rs : List BReading) (s : Shape) :=
  rs.filterMap (form s.quant true) ++ rs.filterMap (form s.quant false)

def choose (S : Segmenter) (compile : Verbalization.Obj → Projections)
    (rs : List BReading) (k : String) (j : Nat) (s : Shape) :=
  (candidates rs s).find? fun o => wf S o && compile o == s.projections k j

/-- Round trip from the compiled constraints. There is no source constraint
sentence or supplied quantifier in the input. -/
def Recovers : Prop :=
  ∀ S objs rs k j s o, choose S (project objs) rs k j s = some o →
    o ∈ candidates rs s ∧ parse S (verbalize o) = some o ∧
    (parse S (verbalize o)).map (fun r => (ucOf objs r, mcOf objs r)) = some (s.projections k j)

theorem recovers : Recovers := by
  intro S objs rs k j s o h
  have ht := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, project_eq] at ht
  have hp := Verbalization.parse_verbalize S o ht.1
  exact ⟨List.mem_of_find?_eq_some h, hp, by rw [hp, Option.map_some, ht.2]⟩

def Refused : Prop :=
  ∀ S objs rs k j s, choose S (project objs) rs k j s = none ↔
    ∀ o ∈ candidates rs s, wf S o = true → (ucOf objs o, mcOf objs o) ≠ s.projections k j

theorem refused : Refused := by
  intro S objs rs k j s
  simp [choose, List.find?_eq_none, project_eq]

/-- The census enumerates the optimized schema. Every selected constraint
has its corresponding occurrence in the specification and conversely. -/
def FromSchema : Prop :=
  ∀ objs k j s, let fast := schemaOfFast objs
    let spec := schemaOf objs
    s ∈ shapes (fast.ucs, fast.mcs) k j ↔ describes (spec.ucs, spec.mcs) k j s

theorem fromSchema : FromSchema := by
  intro objs k j s
  rw [schemaOfFast_eq]
  exact selected ..

def Correct : Prop := Recovers ∧ Refused ∧ FromSchema

theorem correct : Correct := ⟨recovers, refused, fromSchema⟩

section
private def owns := Verbalization.bin ["Region"] ["belongs","to"] ["MonoView"]
private def inverse := Verbalization.bin ["MonoView"] ["contains"] ["Region"]
private def vocabulary := Verbalization.vocabulary [["Region"], ["MonoView"]]
private def pick (as : List BReading) (j : Nat) (s : Shape) :=
  choose vocabulary (project [.readings owns as false]) (owns :: as) (pascalOf owns) j s

-- Prefer the lead reading of the constrained role. With no inverse use
-- the same primary sentence with the second role bound by "that".
#guard pick [] 1 .unique == form .atMostOne false owns
#guard pick [inverse] 1 .unique == form .atMostOne true inverse
#guard pick [inverse] 0 .unique == form .atMostOne true owns
#guard pick [] 0 (.combined [(pascalOf owns,0)]) == form .exactlyOne true owns
#guard pick [] 0 (.mandatory [(pascalOf owns,0)]) == form .some true owns
#guard pick [] 1 (.mandatory [(pascalOf owns,1)]) == form .some false owns
#guard pick [] 0 (.combined [(pascalOf owns,1)]) == none
#guard shapes ([("R",[0])], [([("R",1)],"R",1)]) "R" 0 == [.unique]
#guard shapes ([("R",[0])], [([("R",1)],"R",1)]) "R" 1 == [.mandatory [("R",1)]]
end

end Core.RoleVerbalization
