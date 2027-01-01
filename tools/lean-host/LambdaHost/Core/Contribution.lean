import LambdaHost.Core.Readings
import Std.Data.HashMap
/-
WHAT EACH SENTENCE GIVES. The reader accepts a sentence it can parse, and the schema is what the sentences say together.
A constraint always constrains a fact type and a rule derives one, so a sentence of either kind from which the schema
takes nothing is a mistake: a reading no fact type declares, a role its noun does not play, or a form that no part of
the core tests. givenBy is what one sentence gives over the declarations of them all; schemaOf is what its sentences
give together (Given), and a constraint or a rule that gives nothing is named (silent), as is one that
says more than it gives (partly) and a rule the schema leaves out (leftOut).
-/
namespace Core.Contribution
open Core
open Verbalization (Words Quant)

abbrev Sentence := Verbalization.Obj

/-- A sentence with the constraint it obliges, where it obliges one. -/
def bodies (o : Sentence) : List Sentence := o :: obliged o

/-- The tests a value sentence gives, one for each role its noun plays, where the noun's value sentences agree. -/
def valued (objs : List Sentence) : Sentence → List Join.JRule
  | .values n vs =>
    if !vs.isEmpty && agreed (valsOf objs) n vs then
      (playedAr objs n).map fun (k, j, ar) => valTest (valKey n) k j ar
    else []
  | _ => []

/-- The literals a value sentence gives, where the noun's value sentences agree. -/
def literals (objs : List Sentence) : Sentence → List Fact
  | .values n vs => if agreed (valsOf objs) n vs then vs.map fun v => (valKey n, [v]) else []
  | _ => []

/-- What a sentence gives the schema, and under a modality the deontic schema, each part as schemaOf and deonticOf read
it, before the rules that cannot stand together are left out. -/
def givenBy (objs : List Sentence) (o : Sentence) : CSchema where
  ucs := (bodies o).flatMap (ucOf objs)
  mcs := (bodies o).flatMap (mcOf objs)
  rules := ruleOf objs o
  tests := testsOf objs o ++ valued objs o ++ (bodies o).flatMap (ringOf objs) ++ (bodies o).flatMap (choiceOf objs) ++
    (obliged o).flatMap (obligedTestsOf objs) ++ conjTestsOf objs false o ++ conjTestsOf objs true o ++
    (comparisonsOf objs [] o ++ (obliged o).flatMap (comparisonsOf objs obligatory))
  lits := literals objs o
  xucs := (bodies o).flatMap (xucOf objs)
  subs := (bodies o).flatMap (subOf objs)
  aggs := aggCandsIn (Join.jruleOf objs) (Join.subPairs objs) (derivedOnly objs) (calcOf objs)
    (mcPosOf (objs.flatMap (mcOf objs))) [o]

def gives (S : CSchema) : Bool :=
  !(S.ucs.isEmpty && S.mcs.isEmpty && S.rules.isEmpty && S.tests.isEmpty && S.lits.isEmpty && S.xucs.isEmpty &&
    S.subs.isEmpty && S.aggs.isEmpty)

/-- The sentences that say a constraint or a rule: every one but a declaration, a fact and a possibility. What a sentence
about exclusive subtypes says beside the subtypes it declares is a choice of its own (Wording.exclusion). -/
def claims : Sentence → Bool
  | .entityType .. | .valueType .. | .subtype .. | .fact .. | .factType .. | .readings .. | .dataType .. | .possible ..
  | .objectifies .. | .exclusiveSubtypes .. => false
  | _ => true

/-- A constraint or a rule from which the schema takes nothing. -/
def silent (objs : List Sentence) (o : Sentence) : Bool := claims o && !gives (givenBy objs o)

/-- A quantifier's bounds are given where a uniqueness says its most and a mandatory its least; a frequency beyond one
says more than either. -/
def bounded : Quant → Bool
  | .atMost n => decide (n = 1)
  | .atLeast n => decide (n ≤ 1)
  | .between n m => decide (n ≤ 1 ∧ m = 1)
  | _ => true

/-- A constraint that says a frequency neither a uniqueness nor a mandatory holds. -/
def partly : Sentence → Bool
  | .quantified q .. => !bounded q
  | .deontic _ (.quantified q ..) => !bounded q
  | .forEach _ _ a | .deontic _ (.forEach _ _ a) =>
    a.ts.any fun t => match t.q with | .quant q => !bounded q | _ => false
  | _ => false

/-- A rule of a sentence none of whose rules a schema holds (rule and agg say which it does), as it reads what no rule
determines or derives no value where one is required. -/
def leftOut (rule : Join.JRule → Bool) (agg : Agg.ARule → Bool) (g : CSchema) : Bool :=
  (!g.rules.isEmpty && !g.rules.any rule && g.tests.isEmpty && g.subs.isEmpty) ||
  (!g.aggs.isEmpty && !g.aggs.any agg)

/-! ## The schema is what its sentences give -/

private theorem both {β : Type} (f : Sentence → List β) (objs : List Sentence) (b : β) :
    b ∈ objs.flatMap f ∨ b ∈ (objs.flatMap obliged).flatMap f ↔ ∃ o ∈ objs, b ∈ (bodies o).flatMap f := by
  simp only [bodies, List.mem_flatMap, List.mem_cons]
  constructor
  · rintro (⟨o, ho, hb⟩ | ⟨c, ⟨o, ho, hc⟩, hb⟩)
    · exact ⟨o, ho, o, .inl rfl, hb⟩
    · exact ⟨o, ho, c, .inr hc, hb⟩
  · rintro ⟨o, ho, c, rfl | hc, hb⟩
    · exact .inl ⟨_, ho, hb⟩
    · exact .inr ⟨c, ⟨o, ho, hc⟩, hb⟩

private theorem mem_valued {objs : List Sentence} {t : Join.JRule} :
    t ∈ valTestsOfV (playedAr objs) (valsOf objs) ↔ ∃ o ∈ objs, t ∈ valued objs o := by
  rw [mem_valTestsOfV]
  constructor
  · rintro ⟨n, vs, k, j, ar, ho, hne, ha, hk, rfl⟩
    refine ⟨_, ho, ?_⟩
    simp only [valued, ha, List.isEmpty_eq_false_iff.mpr hne, Bool.not_false, Bool.and_self, ite_true, List.mem_map]
    exact ⟨(k, j, ar), hk, rfl⟩
  · rintro ⟨o, ho, ht⟩
    cases o with
    | values n vs =>
      simp only [valued] at ht
      split at ht
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        obtain ⟨⟨k, j, ar⟩, hk, rfl⟩ := List.mem_map.mp ht
        exact ⟨n, vs, k, j, ar, ho, h.1, h.2, hk, rfl⟩
      · cases ht
    | _ => cases ht

private theorem mem_literals {objs : List Sentence} {f : Fact} :
    f ∈ (schemaOf objs).lits ↔ ∃ o ∈ objs, f ∈ literals objs o := by
  rw [show (schemaOf objs).lits = litsOfV (valsOf objs) from rfl, mem_litsOfV]
  constructor
  · rintro ⟨n, vs, v, ho, ha, hv, rfl⟩
    refine ⟨_, ho, ?_⟩
    simp only [literals, ha, ite_true, List.mem_map]
    exact ⟨v, hv, rfl⟩
  · rintro ⟨o, ho, ht⟩
    cases o with
    | values n vs =>
      simp only [literals] at ht
      split at ht
      · rename_i h
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact ⟨n, vs, v, ho, h, hv, rfl⟩
      · cases ht
    | _ => cases ht

private theorem mem_tests_given {objs : List Sentence} {t : Join.JRule} :
    t ∈ (schemaOf objs).tests ∨ t ∈ (deonticOf objs).tests ↔ ∃ o ∈ objs, t ∈ (givenBy objs o).tests := by
  have rings := both (ringOf objs) objs t
  have choices := both (choiceOf objs) objs t
  have values := mem_valued (objs := objs) (t := t)
  simp only [schemaOf, deonticOf, givenBy, List.mem_append, List.mem_eraseDups] at *
  constructor
  · rintro ((((((h | h) | h) | h) | h) | h) | ((((h | h) | h) | h) | h))
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.mp h
      exact ⟨o, ho, by simp only [h, true_or]⟩
    · obtain ⟨o, ho, h⟩ := values.mp h
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := rings.mp (.inl h)
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := choices.mp (.inl h)
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.mp h
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.mp h
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      obtain ⟨o, ho, hc⟩ := List.mem_flatMap.mp hc
      have h : t ∈ (obliged o).flatMap (obligedTestsOf objs) := List.mem_flatMap.mpr ⟨c, hc, h⟩
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := rings.mp (.inr h)
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := choices.mp (.inr h)
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨o, ho, h⟩ := List.mem_flatMap.mp h
      exact ⟨o, ho, by simp only [h, true_or, or_true]⟩
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      obtain ⟨o, ho, hc⟩ := List.mem_flatMap.mp hc
      have h : t ∈ (obliged o).flatMap (comparisonsOf objs obligatory) := List.mem_flatMap.mpr ⟨c, hc, h⟩
      exact ⟨o, ho, by simp only [h, or_true]⟩
  · rintro ⟨o, ho, ((((((h | h) | h) | h) | h) | h) | h) | (h | h)⟩
    · have h : t ∈ objs.flatMap (testsOf objs) := List.mem_flatMap.mpr ⟨o, ho, h⟩
      simp only [h, true_or]
    · simp only [values.mpr ⟨o, ho, h⟩, true_or, or_true]
    · rcases rings.mpr ⟨o, ho, h⟩ with h | h <;> simp only [h, true_or, or_true]
    · rcases choices.mpr ⟨o, ho, h⟩ with h | h <;> simp only [h, true_or, or_true]
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      have h : t ∈ (objs.flatMap obliged).flatMap (obligedTestsOf objs) :=
        List.mem_flatMap.mpr ⟨c, List.mem_flatMap.mpr ⟨o, ho, hc⟩, h⟩
      simp only [h, true_or, or_true]
    · have h : t ∈ objs.flatMap (conjTestsOf objs false) := List.mem_flatMap.mpr ⟨o, ho, h⟩
      simp only [h, true_or, or_true]
    · have h : t ∈ objs.flatMap (conjTestsOf objs true) := List.mem_flatMap.mpr ⟨o, ho, h⟩
      simp only [h, true_or, or_true]
    · have h : t ∈ objs.flatMap (comparisonsOf objs []) := List.mem_flatMap.mpr ⟨o, ho, h⟩
      simp only [h, true_or, or_true]
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      have h : t ∈ (objs.flatMap obliged).flatMap (comparisonsOf objs obligatory) :=
        List.mem_flatMap.mpr ⟨c, List.mem_flatMap.mpr ⟨o, ho, hc⟩, h⟩
      simp only [h, or_true]

/-- Every constraint of the schema and of the deontic schema is given by one of its sentences, and whatever constraint a
sentence gives is in one of them; every rule and aggregate the schema holds is given by one of its sentences. So a
sentence that gives nothing leaves its constraint out of the app, and one the check does not name does not. -/
def Given : Prop :=
  ∀ objs : List Sentence,
    (∀ u, u ∈ (schemaOf objs).ucs ∨ u ∈ (deonticOf objs).ucs ↔ ∃ o ∈ objs, u ∈ (givenBy objs o).ucs) ∧
    (∀ m, m ∈ (schemaOf objs).mcs ∨ m ∈ (deonticOf objs).mcs ↔ ∃ o ∈ objs, m ∈ (givenBy objs o).mcs) ∧
    (∀ x, x ∈ (schemaOf objs).xucs ∨ x ∈ (deonticOf objs).xucs ↔ ∃ o ∈ objs, x ∈ (givenBy objs o).xucs) ∧
    (∀ s, s ∈ (schemaOf objs).subs ∨ s ∈ (deonticOf objs).subs ↔ ∃ o ∈ objs, s ∈ (givenBy objs o).subs) ∧
    (∀ t, t ∈ (schemaOf objs).tests ∨ t ∈ (deonticOf objs).tests ↔ ∃ o ∈ objs, t ∈ (givenBy objs o).tests) ∧
    (∀ f, f ∈ (schemaOf objs).lits ↔ ∃ o ∈ objs, f ∈ (givenBy objs o).lits) ∧
    (∀ r ∈ (schemaOf objs).rules, ∃ o ∈ objs, r ∈ (givenBy objs o).rules) ∧
    (∀ a ∈ (schemaOf objs).aggs, ∃ o ∈ objs, a ∈ (givenBy objs o).aggs) ∧
    ∀ o, silent objs o = true ↔ claims o = true ∧ gives (givenBy objs o) = false

theorem covers : Given := fun objs =>
  ⟨fun u => both (ucOf objs) objs u, fun m => both (mcOf objs) objs m, fun x => both (xucOf objs) objs x,
    fun s => both (subOf objs) objs s, fun _ => mem_tests_given, fun _ => mem_literals,
    fun r hr => List.mem_flatMap.mp (mem_keptOf_rules hr).1,
    fun a ha => by
      obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp (mem_keptOf_aggs ha)
      exact ⟨o, ho, List.mem_filterMap.mpr ⟨o, List.mem_singleton_self _, he⟩⟩,
    fun o => by simp [silent]⟩

/-! ## The same, over the declared readings, the roles and the rules compiled once -/

/-- givenBy of each of the sentences os, what the declarations say worked out once for them all; sh the fact types that
the rules derive short, as compileFast answers them. It takes the sentences together: a function of one sentence would
be compiled with the declarations' tables inside it, formed again at each. -/
def givenFast (objs : List Sentence) (sh : List String) (os : List Sentence) : List CSchema :=
  let ds := namedOf objs
  let as := altsOf objs
  let dk := declsIn ds objs
  let sp := Join.subPairs objs
  let res := resolveIn ds as
  let vt := (valueNouns objs).contains
  let jr := Join.jruleOfIn sp vt res
  let pr := playedArIn (roleTableAr sp ds objs)
  let pa := playedAllIn (roleTableAll sp ds objs)
  let pl := playedIn (roleTable ds objs)
  let po := popIn sp res vt pr
  let B := mcPosOf (objs.flatMap (mcOfD ds as pa))
  let vals := valsOf objs
  let cmp := comparisonsIn sp res vt
  let cs := calcSaidD ds (objs.flatMap (ucOfD ds as)) objs
  let cr := calcOfD ds as dk sp jr cs
  os.map fun o =>
  { ucs := (bodies o).flatMap (ucOfD ds as)
    mcs := (bodies o).flatMap (mcOfD ds as pa)
    rules := ruleOfD ds as dk sp vt po jr o
    tests := testsOfD ds as dk jr o ++ (match o with
        | .values n vs =>
          if !vs.isEmpty && agreed vals n vs then (pr n).map fun (k, j, ar) => valTest (valKey n) k j ar else []
        | _ => []) ++ (bodies o).flatMap (ringOfD ds as) ++ (bodies o).flatMap (choiceOfIn sp vt res sh pl) ++
      (obliged o).flatMap (obligedTestsIn jr) ++ conjTestsIn jr false o ++ conjTestsIn jr true o ++
      (cmp [] o ++ (obliged o).flatMap (cmp obligatory))
    lits := match o with
      | .values n vs => if agreed vals n vs then vs.map fun v => (valKey n, [v]) else []
      | _ => []
    xucs := (bodies o).flatMap (xucOfIn res)
    subs := (bodies o).flatMap (Join.jsubOfIn sp vt res)
    aggs := aggCandsIn jr sp (derivedOnlyD ds as dk) cr B [o] }

/-- What the census asks of each sentence is what the sentence gives. -/
def Fast : Prop := ∀ objs os : List Sentence, givenFast objs (compileFast objs).2 os = os.map (givenBy objs)

theorem givenFast_eq : Fast := by
  intro objs os
  refine List.map_congr_left fun o _ => ?_
  simp only [givenFast, givenBy, compileFast_eq, jruleOfIn_eq, jsubOfIn_eq, playedIn_eq, playedAllIn_eq, playedArIn_eq,
    declsIn_eq, popIn_eq, ucOfD_eq, mcOfD_eq, ruleOfD_eq, testsOfD_eq, obligedTestsOf, xucOfIn_eq, choiceOfIn_eq,
    ringOfD_eq, derivedOnlyD_eq, calcOfD_eq, conjTestsOf, comparisonsIn_eq]
  cases o <;> rfl

/-- One name per thing: the types that the sentences declare in more than one way, with two reference modes or as an
entity type and as a value type, each way with the sentence that says it. Two packages that do so mean two things by one
name, and a fact of the one would stand for the other. An entity type said without its reference mode agrees with any. -/
def declaredTwoWays (said : List (String × Verbalization.Obj)) : List (String × List (String × String)) :=
  let (order, ways) := said.foldl (fun (order, (ways : Std.HashMap String (List (String × String)))) (s, o) =>
    match (match o with
      | .entityType n m => some (n, m)
      | .valueType n => some (n, "a value type")
      | _ => none) with
    | some (n, way) =>
      let n := " ".intercalate n
      let had := ways.getD n []
      if had.any (·.1 == way) then (order, ways)
      else (if had.isEmpty then n :: order else order, ways.insert n (had ++ [(way, s)]))
    | none => (order, ways)) (([] : List String), {})
  order.reverse.filterMap fun n =>
    let ws := ways.getD n []
    -- "" is an entity type whose reference mode is not said
    let told := if ws.any fun w => w.1 != "" && w.1 != "a value type" then ws.filter (·.1 != "") else ws
    if told.length < 2 then none else some (n, told)

end Core.Contribution
