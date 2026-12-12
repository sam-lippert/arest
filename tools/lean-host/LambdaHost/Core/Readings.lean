import LambdaHost.Core.Root
import LambdaHost.Core.Join
/-
AN APP IS DERIVED FROM READINGS. The root (Core.app_from_facts_least) starts from a schema population; this module
starts one step earlier, from sentences. A sentence is parsed by Proposition 1's parser (Verbalization.parse, over any
segmentation that splits a well-formed reading back into it), the objects parsed are written as the metaschema's
facts (describeC of schemaOf), and that population is accepted and is the app's schema, so the root applies to it.
The app depends on the objects parsed only, and each is what its own primary reading parses to (Proposition 1's round
trip), so a sentence and its primary reading give one app.

What a sentence contributes. A fact type is a declared reading (a fact-type sentence), named by where it is first
declared, so two declared readings never share a name. Of the families Proposition 1 admits, the core compiles three,
each only where the readings it names are declared fact types and the one it constrains or derives is binary, and the
rest contribute nothing to the app here:
  - uniqueness: "Each A pred at most one B" and "Each A pred exactly one B", and a frequency whose most is one
    ("at most 1", "between 0 and 1", "between 1 and 1"), span the reading's first role; "Each A, B combination occurs at most once in the population of" a binary reading
    whose nouns are A and B spans both;
  - mandatory: "Each A pred exactly one B", "… at least one B", "… some B", and a frequency whose least is one or more
    ("at least n", "between n and m" with n at least one), oblige every A, an object that plays a role an asserted
    binary fact type gives A, to play the reading's first role; where A plays no such role the sentence adds nothing;
  - a rule whose consequent is a declared derived binary fact type, not also declared asserted, compiled to a join
    (Join.jruleOf): each antecedent a leg, said or denied, its role terms the join's variables and its quoted values
    selections, where no antecedent compares two values; and a rule over bare nouns whose two said antecedents chain
    the consequent's nouns in either order (A q C if A p B and B r C, or if B r C and A p B). Of those, the rules kept
    are those with no leg over an object type's population and whose denied antecedents each read a fact type no parsed rule concludes and no
    sentence declares derived (keepFixed), so what a rule denies is the population's while the rules run and the
    root's model is theirs. "if" and "if and only if" derive
    alike.
Of a frequency only the uniqueness or mandatory it implies is compiled, not its counts. A sentence in a reading no
fact-type sentence declares (an inverse reading among them, and a quantifier over a reading whose role binds a hyphened
adjective, which Proposition 1 does not cover either), a deontic sentence, a ring, a value, subtype or choice constraint, a rule that compares values, a rule over bare nouns of other shape, a rule over an
asserted consequent (a subset or equality constraint that rejects rather than fills), a rule with a leg over an object type's population, a
rule denying a fact type a rule concludes or a sentence declares derived, and a constraint over, or a rule concluding,
a fact type that is not binary are not yet compiled by the core, so the theorem here is silent about them.
-/
namespace Core
open Mu Algebra
open Verbalization (BReading Words Quant Segmenter)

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

/-- Whether a reading is declared derived and not also declared asserted. -/
def derivedOnly (objs : List Verbalization.Obj) (c : BReading) : Bool :=
  objs.any (fun o => match o with
    | .factType r d => r == c && d
    | .readings r _ d => r == c && d
    | _ => false) &&
  !objs.any (fun o => match o with
    | .factType r d => r == c && !d
    | .readings r _ d => r == c && !d
    | _ => false)

/-- A compiled join the core's round runs: a binary consequent, no comparison, and no leg over an object type's
population, which a population holds no facts of (Join.typeKey). Each other leg reads a declared fact type with one
argument for each of its roles, at whatever arity it is declared; a fact of another arity in the population matches no
such leg, and BinOn asks the arity only of the fact types a constraint covers. -/
def roundJoin (r : Join.JRule) : Bool :=
  r.cmps.isEmpty && r.out.length == 2 && r.legs.all fun l => !l.ft.startsWith "OT "

def ruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule
  | .rule _ c [(false, p), (false, q)] =>
    match ftKey objs c, ftKey objs p, ftKey objs q with
    | some kc, some kp, some kq =>
      if derivedOnly objs c then
        if chain c p q then [Join.chainJ kp kq kc] else if chain c q p then [Join.chainJ kq kp kc] else []
      else []
    | _, _, _ => []
  | o@(.drule _ c _) =>
    match Join.jruleOf objs o with
    | some (_, r) => if derivedOnly objs c.r && roundJoin r then [r] else []
    | none => []
  | _ => []

/-- A reading's fact type name among readings already listed. -/
def ftKeyIn (ds : List BReading) (r : BReading) : Option String := (ds.idxOf? r).map fun i => "FT" ++ Nat.repr i

/-- The fact types a parsed rule concludes or a sentence declares derived: what a rule may add to, whether or not the
core compiles that rule. -/
def unfixedIn (ds : List BReading) (objs : List Verbalization.Obj) : List String :=
  objs.filterMap fun o => match o with
    | .rule _ c _ => ftKeyIn ds c
    | .drule _ c _ => ftKeyIn ds c.r
    | .factType r true => ftKeyIn ds r
    | .readings r _ true => ftKeyIn ds r
    | _ => none

/-- The rules whose denied legs each read a fact type none of U and none of the rules derives: what a denied leg
denies is then the population's, fixed while the rules run. -/
def keepFixed (U : List String) (C : List Join.JRule) : List Join.JRule :=
  C.filter fun r => r.legs.all fun l => !l.neg || (!U.contains l.ft && C.all fun r' => r'.head != l.ft)

theorem mem_keepFixed {U : List String} {C : List Join.JRule} {r : Join.JRule} (h : r ∈ keepFixed U C) : r ∈ C :=
  (List.mem_filter.mp h).1

theorem keepFixed_fixed (U : List String) (C : List Join.JRule) : Join.DeniedFixed (keepFixed U C) := by
  intro r hr l hl hn r' hr' heq
  have h := List.all_eq_true.mp (List.mem_filter.mp hr).2 l hl
  simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h.2 r' (mem_keepFixed hr') heq

/-- The schema the objects parsed say. -/
def schemaOf (objs : List Verbalization.Obj) : CSchema where
  ucs := objs.flatMap (ucOf objs)
  mcs := objs.flatMap (mcOf objs)
  rules := keepFixed (unfixedIn (declared objs) objs) (objs.flatMap (ruleOf objs))

/-! ### The schema computed once over the corpus

schemaOf says what the schema is; computed as written, every quantified sentence finds the roles its noun plays by
naming every declared reading again, so its cost is cubic in the corpus. schemaOfFast lists the declared readings once
and the roles each noun plays once, and is the same schema (schemaOfFast_eq). -/

theorem ftKey_eq (objs : List Verbalization.Obj) (r : BReading) : ftKey objs r = ftKeyIn (declared objs) r := rfl

/-- The roles each declared asserted binary fact type gives its two nouns: (noun, fact type, position). -/
def roleTable (ds : List BReading) (objs : List Verbalization.Obj) : List (Words × String × Nat) :=
  objs.flatMap fun o => match o with
    | .factType r false =>
      match r.mids, ftKeyIn ds r with
      | [m], some k => [(r.head, k, 0), (m.2.2, k, 1)]
      | _, _ => []
    | _ => []

/-- The roles a noun plays, read from the role table. -/
def playedIn (rt : List (Words × String × Nat)) (a : Words) : List (String × Nat) :=
  rt.filterMap fun t => if t.1 = a then some t.2 else none

theorem played_eq (objs : List Verbalization.Obj) (a : Words) :
    played objs a = playedIn (roleTable (declared objs) objs) a := by
  simp only [played, playedIn, roleTable, List.filterMap_flatMap]
  congr 1
  funext o
  cases o with
  | factType r d =>
    cases d with
    | true => rfl
    | false =>
      simp only [rolesOf, ← ftKey_eq]
      split <;> (try split) <;> simp_all [List.filterMap_cons] <;> split <;> split <;> simp_all
  | _ => rfl

def ucOfD (ds : List BReading) : Verbalization.Obj → List (String × List Nat)
  | .quantified q a p b t =>
    if uniqQ q then (ftKeyIn ds (qReading a p b t)).toList.map fun k => (k, [0]) else []
  | .combination ns r =>
    match r.mids, ftKeyIn ds r with
    | [m], some k => if ns == [r.head, m.2.2] || ns == [m.2.2, r.head] then [(k, [0, 1])] else []
    | _, _ => []
  | _ => []

def mcOfD (ds : List BReading) (pl : Words → List (String × Nat)) :
    Verbalization.Obj → List (List (String × Nat) × String × Nat)
  | .quantified q a p b t =>
    if mandQ q && !(pl a).isEmpty then
      (ftKeyIn ds (qReading a p b t)).toList.map fun k => (pl a, k, 0)
    else []
  | _ => []

def ruleOfD (ds : List BReading) (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule
  | .rule _ c [(false, p), (false, q)] =>
    match ftKeyIn ds c, ftKeyIn ds p, ftKeyIn ds q with
    | some kc, some kp, some kq =>
      if derivedOnly objs c then
        if chain c p q then [Join.chainJ kp kq kc] else if chain c q p then [Join.chainJ kq kp kc] else []
      else []
    | _, _, _ => []
  | o@(.drule _ c _) =>
    match Join.jruleOf objs o with
    | some (_, r) => if derivedOnly objs c.r && roundJoin r then [r] else []
    | none => []
  | _ => []

/-- The schema the objects parsed say, with the declared readings and the role table each computed once. -/
def schemaOfFast (objs : List Verbalization.Obj) : CSchema :=
  let ds := declared objs
  let rt := roleTable ds objs
  { ucs := objs.flatMap (ucOfD ds), mcs := objs.flatMap (mcOfD ds (playedIn rt)),
    rules := keepFixed (unfixedIn ds objs) (objs.flatMap (ruleOfD ds objs)) }

theorem schemaOfFast_eq (objs : List Verbalization.Obj) : schemaOfFast objs = schemaOf objs := by
  have hu : ucOfD (declared objs) = ucOf objs := by
    funext o; cases o <;> rfl
  have hm : mcOfD (declared objs) (playedIn (roleTable (declared objs) objs)) = mcOf objs := by
    funext o
    cases o <;> simp only [mcOfD, mcOf, ← played_eq, ← ftKey_eq]
  have hr : ruleOfD (declared objs) objs = ruleOf objs := by
    funext o; cases o <;> rfl
  simp only [schemaOfFast, schemaOf, hu, hm, hr]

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
  refine ⟨fun u hu k hk => ?_, fun m hm => ?_, fun r hr => ?_⟩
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
  · obtain ⟨o, _, hr⟩ := List.mem_flatMap.mp (mem_keepFixed hr)
    unfold ruleOf at hr
    split at hr
    · split at hr
      · split at hr
        · split at hr
          · simp only [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩
          · split at hr
            · simp only [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩
            · simp at hr
        · simp at hr
      · simp at hr
    · split at hr
      · split at hr
        · rename_i hc
          simp only [List.mem_singleton] at hr; subst hr
          simp only [roundJoin, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
          exact hc.2.1
        · simp at hr
      · simp at hr
    · simp at hr

/-- The objects' schema population is accepted, and read back as their schema. -/
theorem readC?_schemaOf (objs : List Verbalization.Obj) :
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) :=
  readC?_describeC _ (schemaOf_WF objs)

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
1's answer and commits the least model of its rules among the populations that hold, of each fact type a rule
denies, only the facts given, as the root says; and the sentences' primary readings parse to
the same objects, so a reading and its primary reading give one app. -/
theorem app_from_readings (S : Segmenter) (reg : Reg) (ts : List (List Verbalization.Tok))
    (objs : List Verbalization.Obj) (hp : ts.mapM (Verbalization.parse S) = some objs) (n : Nat)
    (P I : List Fact) (h : BinOn (schemaOf objs).binFTs (P ++ I)) :
    let Sch := schemaOf objs
    let M := iterSpec Sch.rules n (P ++ I)
    readC? (describeC Sch) = some Sch ∧
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse S) = some objs ∧
      Den coreTable reg (createF Sch n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec Sch n P I).toV ∧
      createSpec Sch n P I = (if validSpec Sch M then Obj.q [popObj M, T] else Obj.q [popObj P, F]) ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn Sch.rules (P ++ I) Q' → Finiteness.Sub (stepSpec Sch.rules Q') Q' →
        Finiteness.Sub M Q') ∧
      (rounds Sch.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec Sch.rules M) M) :=
  ⟨readC?_schemaOf objs, mapM_primary S ts objs hp,
    app_from_facts_least reg _ _ (readC?_schemaOf objs) n P I h (keepFixed_fixed _ _)⟩

/-- The same over the precursor's segmentation: the vocabulary's declared nouns, longest first. -/
theorem app_from_readings_vocabulary (V : List Words) (reg : Reg) (ts : List (List Verbalization.Tok))
    (objs : List Verbalization.Obj) (hp : ts.mapM (Verbalization.parse (Verbalization.vocabulary V)) = some objs)
    (n : Nat) (P I : List Fact) (h : BinOn (schemaOf objs).binFTs (P ++ I)) :
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) ∧
      Den coreTable reg (createF (schemaOf objs) n).toV (Obj.q [popObj P, popObj I]).toV =
        some (createSpec (schemaOf objs) n P I).toV :=
  ⟨readC?_schemaOf objs, app_from_facts reg _ _ (readC?_schemaOf objs) n P I h⟩

end Core
