import LambdaHost.Core.Root
import LambdaHost.Verbalization
/-
AN APP IS DERIVED FROM READINGS. The root (Core.app_from_facts_least) starts from a schema population; this module
starts one step earlier, from sentences. A sentence is parsed by Proposition 1's parser (Verbalization.parse, over any
segmentation that splits a well-formed reading back into it), the objects parsed are written as the metaschema's
facts (describeC of schemaOf), and that population is accepted and is the app's schema, so the root applies to it.
The app depends on the objects parsed only, and each is what its own primary reading parses to (Proposition 1's round
trip), so a sentence and its primary reading give one app.

What a sentence contributes. A fact type is a declared reading (a fact-type sentence), named by where it is first
declared, so two declared readings never share a name. Of the families Proposition 1 admits, the core compiles three,
each only where every reading it names is a declared binary fact type, and the rest contribute nothing to the app here:
  - uniqueness: "Each A pred at most one B" and "Each A pred exactly one B", and a frequency whose most is one
    ("at most 1", "between 0 and 1", "between 1 and 1"), span the reading's first role; "Each A, B combination occurs at most once in the population of" a binary reading
    whose nouns are A and B spans both;
  - mandatory: "Each A pred exactly one B", "… at least one B", "… some B", and a frequency whose least is one or more
    ("at least n", "between n and m" with n at least one), oblige every A, an object that plays a role an asserted
    binary fact type gives A, to play the reading's first role; where A plays no such role the sentence adds nothing;
  - a rule whose consequent is a declared derived binary fact type and whose two antecedents, both said and both
    declared, chain its nouns in either order (A q C if A p B and B r C, or if B r C and A p B), derived by the core's
    join, where that reading is not also declared asserted; "if" and "if and only if" give one least model.
Of a frequency only the uniqueness or mandatory it implies is compiled, not its counts. A sentence in a reading no
fact-type sentence declares (an inverse reading among them, and a quantifier over a reading whose role binds a hyphened
adjective, which Proposition 1 does not cover either), a deontic sentence, a ring, a value, subtype or choice constraint, a denied antecedent, a rule of other shape, a rule over an
asserted consequent (a subset or equality constraint that rejects rather than fills), and a fact type of other arity are
not yet compiled by the core, so the theorem here is silent about them.
-/
namespace Core
open Mu Algebra
open Verbalization (BReading Words Quant Segmenter)

/-- The declared readings, in the order declared. -/
def declared (objs : List Verbalization.Obj) : List BReading :=
  objs.filterMap fun o =>
    match o with
    | .factType r _ => some r
    | _ => none

/-- A declared reading's fact type name: its place among the declared readings. -/
def ftKey (objs : List Verbalization.Obj) (r : BReading) : Option String :=
  ((declared objs).idxOf? r).map fun i => "FT" ++ Nat.repr i

/-- The binary reading a quantified sentence quantifies: a pred b tail. -/
def qReading (a p b t : Words) : BReading := ⟨a, [(p, [], b)], t⟩

/-- The quantifiers that are a uniqueness over the first role, and those that are a mandatory one. -/
def uniqQ : Quant → Bool
  | .atMostOne | .exactlyOne | .atMost 1 | .between 0 1 | .between 1 1 => true
  | _ => false

def mandQ : Quant → Bool
  | .exactlyOne | .atLeastOne | .some => true
  | .atLeast n | .between n _ => decide (1 ≤ n)
  | _ => false

/-- The roles a declared asserted binary fact type gives a noun. -/
def rolesOf (objs : List Verbalization.Obj) (a : Words) : Verbalization.Obj → List (String × Nat)
  | .factType r false =>
    match r.mids, ftKey objs r with
    | [m], some k => (if r.head = a then [(k, 0)] else []) ++ (if m.2.2 = a then [(k, 1)] else [])
    | _, _ => []
  | _ => []

/-- Every role a noun plays among the objects. -/
def played (objs : List Verbalization.Obj) (a : Words) : List (String × Nat) := objs.flatMap (rolesOf objs a)

def ucOf (objs : List Verbalization.Obj) : Verbalization.Obj → List (String × List Nat)
  | .quantified q a p b t =>
    if uniqQ q then (ftKey objs (qReading a p b t)).toList.map fun k => (k, [0]) else []
  | .combination ns r =>
    match r.mids, ftKey objs r with
    | [m], some k => if ns == [r.head, m.2.2] || ns == [m.2.2, r.head] then [(k, [0, 1])] else []
    | _, _ => []
  | _ => []

def mcOf (objs : List Verbalization.Obj) : Verbalization.Obj → List (List (String × Nat) × String × Nat)
  | .quantified q a p b t =>
    if mandQ q && !(played objs a).isEmpty then
      (ftKey objs (qReading a p b t)).toList.map fun k => (played objs a, k, 0)
    else []
  | _ => []

/-- A join rule A q C if A p B and B r C: the antecedents' names in join order where the nouns chain. -/
def chain (c p q : BReading) : Bool :=
  match c.mids, p.mids, q.mids with
  | [mc], [mp], [mq] => c.head == p.head && mp.2.2 == q.head && mq.2.2 == mc.2.2
  | _, _, _ => false

def ruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Rule
  | .rule _ c [(false, p), (false, q)] =>
    match ftKey objs c, ftKey objs p, ftKey objs q with
    | some kc, some kp, some kq =>
      if objs.contains (.factType c true) && !objs.contains (.factType c false) then
        if chain c p q then [(kp, kq, kc)] else if chain c q p then [(kq, kp, kc)] else []
      else []
    | _, _, _ => []
  | _ => []

/-- The schema the objects parsed say. -/
def schemaOf (objs : List Verbalization.Obj) : CSchema where
  ucs := objs.flatMap (ucOf objs)
  mcs := objs.flatMap (mcOf objs)
  rules := objs.flatMap (ruleOf objs)

theorem rolesOf_lt (objs : List Verbalization.Obj) (a : Words) (o : Verbalization.Obj) :
    ∀ fp ∈ rolesOf objs a o, fp.2 < 2 := by
  intro fp hfp
  unfold rolesOf at hfp
  split at hfp
  · split at hfp
    · simp only [List.mem_append] at hfp
      rcases hfp with h | h <;> split at h <;> simp_all
    · simp at hfp
  · simp at hfp

theorem schemaOf_WF (objs : List Verbalization.Obj) : WF (schemaOf objs) := by
  refine ⟨fun u hu k hk => ?_, fun m hm => ?_⟩
  · obtain ⟨o, _, hu⟩ := List.mem_flatMap.mp hu
    unfold ucOf at hu
    split at hu
    · split at hu
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; simp at hk; omega
      · simp at hu
    · split at hu
      · split at hu
        · simp only [List.mem_singleton] at hu; subst hu; simp at hk; omega
        · simp at hu
      · simp at hu
    · simp at hu
  · obtain ⟨o, _, hm⟩ := List.mem_flatMap.mp hm
    unfold mcOf at hm
    split at hm
    · split at hm
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
        refine ⟨fun fp hfp => ?_, by simp⟩
        simp only [played] at hfp
        obtain ⟨o', _, h'⟩ := List.mem_flatMap.mp hfp
        exact rolesOf_lt objs _ o' fp h'
      · simp at hm
    · simp at hm

/-- A schema read from readings names no grant fact type: an app designates the fact type that answers authorization
by an instance fact of the app, which no verbalization of this fragment declares. -/
theorem schemaOf_grant (objs : List Verbalization.Obj) : (schemaOf objs).grant = none := by
  simp [schemaOf]

/-- So no rule of a schema read from readings derives its grant fact type. -/
theorem schemaOf_grantAsserted (objs : List Verbalization.Obj) : GrantAsserted (schemaOf objs) := by
  intro g hg; rw [schemaOf_grant] at hg; cases hg

/-- The objects' schema population is accepted, and read back as their schema. -/
theorem readC?_schemaOf (objs : List Verbalization.Obj) :
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) :=
  readC?_describeC _ (schemaOf_WF objs) (schemaOf_grantAsserted objs)

/-- Each parsed object is what its primary reading parses to (Proposition 1's round trip). -/
theorem parse_primary (S : Segmenter) {t : List Verbalization.Tok} {o : Verbalization.Obj}
    (h : Verbalization.parse S t = some o) : Verbalization.parse S (Verbalization.verbalize o) = some o := by
  have := Verbalization.roundTrip S t o h
  simpa using this

/-- Sentences, parsed one by one, and their primary readings parse to the same objects. -/
theorem mapM_primary (S : Segmenter) :
    ∀ (ts : List (List Verbalization.Tok)) (objs : List Verbalization.Obj),
      ts.mapM (Verbalization.parse S) = some objs →
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse S) = some objs
  | [], objs, h => by simp at h; subst h; rfl
  | t :: ts, objs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o, ho, os, hos, rfl⟩ := h
    simp only [List.map_cons, List.mapM_cons, parse_primary S ho, mapM_primary S ts os hos,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The root from readings. Sentences that parse, under any segmentation Proposition 1 admits, give a schema
population that is accepted and read back as their schema; compiled, that app runs under lambda's own mu to Theorem
1's answer and commits the least model of its rules, as the root says; and the sentences' primary readings parse to
the same objects, so a reading and its primary reading give one app. -/
theorem app_from_readings (S : Segmenter) (reg : Reg) (ts : List (List Verbalization.Tok))
    (objs : List Verbalization.Obj) (hp : ts.mapM (Verbalization.parse S) = some objs) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) :
    let Sch := schemaOf objs
    let M := iterSpec Sch.rules n (P ++ I)
    readC? (describeC Sch) = some Sch ∧
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse S) = some objs ∧
      Den coreTable reg (createF Sch n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec Sch n P I).toV ∧
      createSpec Sch n P I = (if validSpec Sch M then Obj.q [popObj M, T] else Obj.q [popObj P, F]) ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Finiteness.Sub (stepSpec Sch.rules Q') Q' → Finiteness.Sub M Q') ∧
      (rounds Sch.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec Sch.rules M) M) :=
  ⟨readC?_schemaOf objs, mapM_primary S ts objs hp,
    app_from_facts_least reg _ _ (readC?_schemaOf objs) n P I h⟩

/-- The same over the precursor's segmentation: the vocabulary's declared nouns, longest first. -/
theorem app_from_readings_vocabulary (V : List Words) (reg : Reg) (ts : List (List Verbalization.Tok))
    (objs : List Verbalization.Obj) (hp : ts.mapM (Verbalization.parse (Verbalization.vocabulary V)) = some objs)
    (n : Nat) (P I : List Fact) (h : AllBin (P ++ I)) :
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) ∧
      Den coreTable reg (createF (schemaOf objs) n).toV (Obj.q [popObj P, popObj I]).toV =
        some (createSpec (schemaOf objs) n P I).toV :=
  have h' := app_from_readings (Verbalization.vocabulary V) reg ts objs hp n P I h
  ⟨h'.1, h'.2.2.1⟩

end Core
