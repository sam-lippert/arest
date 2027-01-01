import LambdaHost.Core.Join
import LambdaHost.Core.Families
/-
THE VALUE COMPARISON CONSTRAINT. NORMA's value comparison selects two roles, as a subset or an equality does, and says
how the value at the first compares with the value at the second in each row of the path that joins them:

  For each Project, if that Project has some Start Date and that Project has some End Date
    then that Start Date is before that End Date.

The path is the antecedents, joined as a rule's are. The comparison is the consequent, an atom whose verb says one of
the six operators (Join.cmpVerb) and whose nouns name no fact type together (Join.cmpAtomIn). So the constraint is a
sentence of the family of rules, "if", and `If some Project has …`, `That Start Date is before that End Date if …` and
`If some Project has some Start Date then that Project has some End Date where that Start Date is before that End Date`
say it too: what the consequent says beside the comparison is a leg of the path (comparisonPath).

It is checked as the join of its path with what the comparison says denied (comparisonTest). The test answers each row
of the path whose two values do not compare (mem_comparisonTest), so it answers none exactly where every row compares
(comparisonTest_nil), and a value nobody knows makes no row. Two values compare as Join.compareVal says, numerals by
what they count.

The test is named by its sentence, in the wording above (comparisonText), which its violations are then listed under.
The tokens of that wording parse to the rule they are said of (parse_comparisonToks), and a role said "some" the first
time and "that" after says the same variable, so the sentence that names a test compiles to it, name and all
(comparisonOf_retold).

What the check of a write costs is Core.ComparisonCost's: the rows the path's roles reach from the facts it changes.
-/
namespace Core.Join
open Verbalization

/-! ### The sentence as text -/

def quantText : Quant → String
  | .atMostOne => "at most one" | .exactlyOne => "exactly one" | .atLeastOne => "at least one" | .some => "some"
  | .atMost n => "at most " ++ toString n | .atLeast n => "at least " ++ toString n
  | .between n m => "at least " ++ toString n ++ " and at most " ++ toString m

def ringText : Ring → String
  | .irreflexive => "is irreflexive" | .asymmetric => "is asymmetric" | .antisymmetric => "is antisymmetric"
  | .symmetric => "is symmetric" | .intransitive => "is intransitive" | .transitive => "is transitive"
  | .acyclic => "is acyclic" | .reflexive => "is reflexive"

def holdsText : Holds → String
  | .atMostOne => "at most one of the following holds:" | .exactlyOne => "exactly one of the following holds:"
  | .atLeastOne => "at least one of the following holds:"

def foldText : Fold → String
  | .count => "is the count of" | .sum => "is the sum of" | .avg => "is the average of" | .max => "is the max of" | .min => "is the min of"

/-- A keyword as it is written, each of them, so that no sentence told loses a word. -/
def kwText : Kw → String
  | .each => "each" | .quant q => quantText q | .isAnEntityType => "is an entity type" | .isAValueType => "is a value type"
  | .isASubtypeOf => "is a subtype of" | .derived => "*" | .slash => "/" | .ring k => ringText k
  | .possibleValuesOf => "the possible values of" | .are => "are" | .holds h => holdsText h | .semi => ";"
  | .forEach => "for each" | .comma => "," | .ifKw => "if" | .that => "that" | .someKw => "some" | .no => "no"
  | .ifSome => "if some" | .ifOpen => "if" | .iff => "if and only if" | .orKw => "or" | .aggOf f => foldText f
  | .andKw => "and" | .thenThat => "then that" | .notTrue => "it is not true that"
  | .combination => "combination occurs at most once in the population of"
  | .inEachPopulationOf => "in each population of" | .combinationOnce => "combination occurs at most once"
  | .lbrace => "{" | .rbrace => "}" | .mutuallyExclusiveSubtypesOf => "are mutually exclusive subtypes of"
  | .deon .obligatory => "it is obligatory that" | .deon .forbidden => "it is forbidden that"
  | .impossible => "it is impossible that" | .possible => "it is possible that" | .moreThanOne => "more than one"
  | .theSame => "the same" | .forSome => "for some" | .dataTypeOf => "the data type of"
  | .cyclesBack => "may cycle back to itself via one or more traversals through"
  | .objectifies => "objectifies \"" | .endQuote => "\""

/-- A token as it is written: a numeral bare, another literal in quotes with an apostrophe in it doubled. -/
def tokText : Tok → String
  | .word w => w
  | .lit v => if (decimal? v).isSome then v else "'" ++ v.replace "'" "''" ++ "'"
  | .sub n => toString n
  | .ref m => "(." ++ m ++ ")"
  | .kw k => kwText k

/-- Whether a token is written against the word before it: a comma, a subscript, and the hyphen of a bound adjective. -/
def written : Tok → Bool
  | .kw .comma | .sub _ => true
  | .word w => w == "-"
  | _ => false

/-- A sentence's tokens as text. -/
def sentenceText (ts : List Tok) : String :=
  (ts.foldl (fun s t => s ++ (if s.isEmpty || written t then "" else " ") ++ tokText t) "").capitalize ++ "."

/-- A role told: "no" as it is, a role with a value bare, and any other "that" where its noun is known and "some" where
it is not. -/
def tellTerm (known : Bool) (t : Term) : Term :=
  { t with q := if t.q = .no then .no else if t.val.isSome then .bare else if known then .that else .some }

/-- Whether an atom's role says a noun, with its subscript, that the terms seen or a role before it say. -/
def knownAt (seen : List (Words × Option Nat)) (a : Atom) (j : Nat) (t : Term) : Bool :=
  (seen ++ (a.ts.mapIdx (keyOf a)).take j).contains (keyOf a j t)

/-- An atom told after the terms seen, each role in turn (tellTerm). -/
def retoldAtom (seen : List (Words × Option Nat)) (a : Atom) : Atom :=
  { a with ts := a.ts.mapIdx fun j t => tellTerm (knownAt seen a j t) t }

/-- The atoms of a path told one after another. -/
def retold : List (Words × Option Nat) → List (Bool × Atom) → List (Bool × Atom)
  | _, [] => []
  | seen, na :: rest => (na.1, retoldAtom seen na.2) :: retold (seen ++ na.2.ts.mapIdx (keyOf na.2)) rest

/-- What a list of atoms tells. -/
def told (as : List (Bool × Atom)) : List (Words × Option Nat) := as.flatMap fun na => na.2.ts.mapIdx (keyOf na.2)

/-- A comparison's sentence over its path: after "For each" and the noun the path opens on, and as the primary wording
of the rule where the path opens on a value or a denial. -/
def comparisonToks (c : Atom) (as : List (Bool × Atom)) : List Tok :=
  match as with
  | (false, a) :: _ => if (a.ts.headD {}).q = .some then forEachIfToks c as else verbalize (.drule false c as)
  | _ => verbalize (.drule false c as)

/-- A comparison's sentence as text, its path and its comparison told in turn, after the modality it is said under. -/
def comparisonText (modal : List Tok) (path : List (Bool × Atom)) (c : Atom) : String :=
  sentenceText (modal ++ comparisonToks (retoldAtom (told path) c) (retold [] path))

/-! ### The sentence as a join -/

/-- The path of a comparison a sentence says: its antecedents, then what its consequent says beside a comparison. -/
def comparisonPath (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (cs : List Atom) (as : List (Bool × Atom)) : List (Bool × Atom) :=
  as ++ (cs.filter fun a => (cmpAtomIn sp res a).isNone).map (false, ·)

/-- The join of a path's legs and comparisons p with what an operator says of two arguments denied, reporting what the
path's said legs bind. -/
def comparisonTest (name : String) (p : List Leg × List Comp) (op : Op) (a b : Arg) : JRule :=
  { head := name, out := saidOut p.1, legs := saidFirst p.1, cmps := p.2 ++ [{ op := op.not, a, b }] }

/-- What the atoms of a comparison and its path share: variables, as a rule's atoms do, the comparison's first. -/
def pathLinks (sp : List (Words × Words)) (path : List (Bool × Atom)) (c : Atom) :
    List ((Words × Option Nat) × (Words × Option Nat)) := linksIn sp (c :: path.map (·.2))

/-- The variables of a comparison and its path, each by its noun and subscript. -/
def pathKeys (sp : List (Words × Words)) (path : List (Bool × Atom)) (c : Atom) : List (Words × Option Nat) :=
  keysOf (pathLinks sp path c) (c :: path.map (·.2))

/-- The legs and comparisons of a path with the operator and the two arguments of the comparison over it, the
variables given. -/
def partsOver (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (path : List (Bool × Atom)) (c : Atom) : Option ((List Leg × List Comp) × Op × Arg × Arg) :=
  (cmpAtomIn sp res c).bind fun op => (joinPartsIn sp vt res al ks path).map fun p =>
    (p, opIn sp vt c op, (argsOf al ks c).headD (.var 0), ((argsOf al ks c).drop 1).headD (.var 0))

/-- Whether an operator asks only if two things are one. -/
def asksWhich : Op → Bool
  | .eq | .ne | .same | .other => true
  | _ => false

/-- Whether an atom compares two things that can be: two values, by what they count or say, or two entities, by whether
they are one. -/
def compares (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (c : Atom) : Bool :=
  (nounsOf c.r).all (valueIn sp vt) ||
    (nounsOf c.r).all (fun n => !valueIn sp vt n) && (cmpAtomIn sp res c).any asksWhich

/-- A comparison over a path as its test (comparisonTest), named by its sentence. -/
def comparisonOf (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (modal : List Tok) (path : List (Bool × Atom)) (c : Atom) : Option JRule :=
  (partsOver sp vt res (pathLinks sp path c) (pathKeys sp path c) path c).map fun q =>
    comparisonTest (comparisonText modal path c) q.1 q.2.1 q.2.2.1 q.2.2.2

/-- What a comparison over a path compiles to: the test of a join, named by the comparison's sentence, where the
comparison's verb says an operator. -/
theorem comparisonOf_some {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))}
    {modal : List Tok} {path : List (Bool × Atom)} {c : Atom} {t : JRule}
    (h : comparisonOf sp vt res modal path c = some t) :
    (∃ op, cmpAtomIn sp res c = some op) ∧ t.head = comparisonText modal path c ∧
      ∃ (p : List Leg × List Comp) (op : Op) (a b : Arg), t = comparisonTest t.head p op a b := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨op, ho, -⟩ := Option.bind_eq_some_iff.mp hq
  exact ⟨⟨op, ho⟩, rfl, q.1, q.2.1, q.2.2.1, q.2.2.2, rfl⟩

/-- A test as its violations are listed: by the sentence that says its constraint, or by the fact type it concludes and
the ones it reads. -/
def testName (q : JRule) : String :=
  if q.head.endsWith "." then q.head else s!"{q.head} over {q.legs.map (·.ft)}"

/-! ### What the test answers -/

/-- The legs a path says. -/
def saidLegs (p : List Leg × List Comp) : List Leg := p.1.filter (!·.neg)
/-- The legs a path denies. -/
def deniedOf (p : List Leg × List Comp) : List Leg := p.1.filter (·.neg)

/-- A row of a path: an assignment that makes each said leg a fact and passes the path's own comparisons, where no
assignment that agrees with it on the said legs makes a denied leg a fact. -/
def Row (P : List Fact) (p : List Leg × List Comp) (σ : Nat → String) : Prop :=
  (∀ l ∈ saidLegs p, (l.ft, l.args.map (ev σ)) ∈ P) ∧
    (∀ l ∈ deniedOf p, ∀ τ : Nat → String, (∀ l' ∈ saidLegs p, ∀ i ∈ vars l'.args, τ i = σ i) →
      (l.ft, l.args.map (ev τ)) ∉ P) ∧
    ∀ c ∈ p.2, holds c.op (ev σ c.a) (ev σ c.b) = true

/-- A comparison's test lists its said legs first, and they bind what it reads where safeB says so. -/
theorem comparisonTest_saidFirst {name : String} {p : List Leg × List Comp} {op : Op} {a b : Arg}
    (hs : safeB { comparisonTest name p op a b with legs := (comparisonTest name p op a b).legs.filter (!·.neg) } =
      true) : SaidFirst (comparisonTest name p op a b) (saidLegs p) (deniedOf p) := by
  have hl : (comparisonTest name p op a b).legs.filter (!·.neg) = saidLegs p := by
    show (saidFirst p.1).filter (!·.neg) = _
    simp only [saidFirst, List.filter_append, List.filter_filter]
    rw [show (p.1.filter fun l => !l.neg && !l.neg) = saidLegs p from by simp [saidLegs],
      List.filter_eq_nil_iff.mpr fun l _ => by simp, List.append_nil]
  rw [hl] at hs
  refine ⟨rfl, fun l h => ?_, fun l h => ?_, (safeB_iff _).mp hs⟩
  · simpa using (List.mem_filter.mp h).2
  · simpa using (List.mem_filter.mp h).2

/-- The test answers each row of the path whose two values do not stand in the operator's relation. -/
theorem mem_comparisonTest {P : List Fact} {name : String} {p : List Leg × List Comp} {op : Op} {a b : Arg}
    (hs : safeB { comparisonTest name p op a b with legs := (comparisonTest name p op a b).legs.filter (!·.neg) } =
      true) (f : Fact) :
    f ∈ derive P (comparisonTest name p op a b) ↔ ∃ σ : Nat → String, Row P p σ ∧
      holds op (ev σ a) (ev σ b) = false ∧ f = (name, (saidOut p.1).map (ev σ)) := by
  rw [mem_derive_saidFirst (comparisonTest_saidFirst hs)]
  refine exists_congr fun σ => ?_
  show _ ∧ _ ∧ (∀ c ∈ p.2 ++ [{ op := op.not, a, b }], _) ∧ _ ↔ _
  simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, holds_not, Bool.not_eq_true', Row]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨h1, h2, ⟨h3, h4⟩, h5⟩

/-- The constraint holds, its test answering nothing, exactly where the two values of every row of the path compare as
it says. A row has both values, so where one is not known nothing is asked of the other. -/
theorem comparisonTest_nil {P : List Fact} {name : String} {p : List Leg × List Comp} {op : Op} {a b : Arg}
    (hs : safeB { comparisonTest name p op a b with legs := (comparisonTest name p op a b).legs.filter (!·.neg) } =
      true) :
    derive P (comparisonTest name p op a b) = [] ↔ ∀ σ : Nat → String, Row P p σ → holds op (ev σ a) (ev σ b) = true := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h σ hr
    cases hv : holds op (ev σ a) (ev σ b) with
    | true => rfl
    | false => exact absurd ((mem_comparisonTest hs _).mpr ⟨σ, hr, hv, rfl⟩) (h _)
  · intro h f hf
    obtain ⟨σ, hr, hv, -⟩ := (mem_comparisonTest hs f).mp hf
    rw [h σ hr] at hv
    cases hv

/-! ### The sentence that names a test compiles to it -/

/-- An atom with each role bare but one said "no". -/
def bareAtomOf (a : Atom) : Atom :=
  { a with ts := a.ts.map fun t => { t with q := if t.q = .no then .no else .bare } }

theorem keyOf_bare (a : Atom) (j : Nat) (t : Term) :
    keyOf (bareAtomOf a) j { t with q := if t.q = .no then .no else .bare } = keyOf a j t := by
  by_cases h : t.q = .no <;> simp [keyOf, bareAtomOf, h]

/-- How a role is told: "no" where it was, and else bare for a value and "that" or "some" for a noun. -/
theorem tell_q (known : Bool) (t : Term) : (t.q = .no ∧ (tellTerm known t).q = .no) ∨
    (t.q ≠ .no ∧ ((tellTerm known t).q = .bare ∧ t.val.isSome = true ∨ (tellTerm known t).q = .that ∨
      (tellTerm known t).q = .some)) := by
  unfold tellTerm
  by_cases h : t.q = .no
  · exact .inl ⟨h, by simp [h]⟩
  · refine .inr ⟨h, ?_⟩
    simp only [h, ↓reduceIte]
    by_cases hv : t.val.isSome = true
    · exact .inl ⟨by simp [hv], hv⟩
    · cases known <;> simp [hv]

theorem tell_tell (known : Bool) (t : Term) : tellTerm known (tellTerm known t) = tellTerm known t := by
  obtain ⟨q, s, v⟩ := t
  cases q <;> cases v <;> cases known <;> rfl

theorem tell_bare (known : Bool) (t : Term) :
    ({ tellTerm known t with q := if (tellTerm known t).q = .no then .no else .bare } : Term) =
      { t with q := if t.q = .no then .no else .bare } := by
  obtain ⟨q, s, v⟩ := t
  cases q <;> cases v <;> cases known <;> rfl

/-- What a role's variable reads of it survives telling. -/
theorem keyOf_tell (a : Atom) (ts : List Term) (j : Nat) (known : Bool) (t : Term) :
    keyOf ⟨a.r, ts⟩ j (tellTerm known t) = keyOf a j t := by
  have hq : (tellTerm known t).q = .no ↔ t.q = .no := by
    rcases tell_q known t with ⟨h1, h2⟩ | ⟨h1, ⟨h2, -⟩ | h2 | h2⟩ <;> simp [h1, h2]
  simp only [keyOf, hq]
  rfl

theorem retoldAtom_get (seen : List (Words × Option Nat)) (a : Atom) (j : Nat) (h : j < (retoldAtom seen a).ts.length)
    (h' : j < a.ts.length) :
    (retoldAtom seen a).ts[j] = tellTerm (knownAt seen a j (a.ts[j])) (a.ts[j]) := by
  simp only [retoldAtom, List.getElem_mapIdx]

theorem length_retoldAtom (seen : List (Words × Option Nat)) (a : Atom) :
    (retoldAtom seen a).ts.length = a.ts.length := by simp only [retoldAtom, List.length_mapIdx]

theorem bare_retold (seen : List (Words × Option Nat)) (a : Atom) : bareAtomOf (retoldAtom seen a) = bareAtomOf a := by
  refine congrArg (Atom.mk a.r) (List.ext_getElem (by simp [retoldAtom]) fun j h1 h2 => ?_)
  have hj : j < a.ts.length := by simpa using h2
  rw [List.getElem_map, List.getElem_map, retoldAtom_get seen a j (by simpa using h1) hj]
  exact tell_bare _ _

theorem bare_retolds : ∀ (as : List (Bool × Atom)) (seen : List (Words × Option Nat)),
    (retold seen as).map (fun na => (na.1, bareAtomOf na.2)) = as.map fun na => (na.1, bareAtomOf na.2)
  | [], _ => rfl
  | na :: as, seen => by
    simp only [retold, List.map_cons, bare_retold, bare_retolds as]

theorem linkOfIn_bare (sp : List (Words × Words)) (a : Atom) : linkOfIn sp (bareAtomOf a) = linkOfIn sp a := by
  unfold linkOfIn
  rw [show subAtomIn sp (bareAtomOf a) = subAtomIn sp a from rfl]
  rcases h : a.ts with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, rest⟩⟩⟩ <;> cases subAtomIn sp a <;>
    simp only [bareAtomOf, h, List.map_cons, List.map_nil]
  rw [show (⟨a.r, _⟩ : Atom) = bareAtomOf a from by simp only [bareAtomOf, h, List.map_cons, List.map_nil]]
  rw [keyOf_bare, keyOf_bare]

theorem linksIn_bare (sp : List (Words × Words)) (atoms : List Atom) :
    linksIn sp (atoms.map bareAtomOf) = linksIn sp atoms := by
  simp only [linksIn, List.filterMap_map]
  exact congrArg (List.filterMap · atoms) (funext (linkOfIn_bare sp))

theorem varKey_bare (al : List ((Words × Option Nat) × (Words × Option Nat))) (a : Atom) (j : Nat) (t : Term) :
    varKey al (bareAtomOf a) j { t with q := if t.q = .no then .no else .bare } = varKey al a j t := by
  simp only [varKey, keyOf_bare]

theorem keysOf_bare (al : List ((Words × Option Nat) × (Words × Option Nat))) (atoms : List Atom) :
    keysOf al (atoms.map bareAtomOf) = keysOf al atoms := by
  unfold keysOf
  rw [List.flatMap_map]
  congr 2
  funext a
  have h : (bareAtomOf a).ts.zipIdx = a.ts.zipIdx.map fun tj =>
      (({ tj.1 with q := if tj.1.q = .no then .no else .bare } : Term), tj.2) := by
    simp only [bareAtomOf, List.zipIdx_map]
    rfl
  rw [h, List.filterMap_map]
  congr 1
  funext tj
  simp only [Function.comp, varKey_bare]

theorem argsOf_bare (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (a : Atom) : argsOf al ks (bareAtomOf a) = argsOf al ks a := by
  apply List.ext_getElem?
  intro j
  rw [argsOf_getElem?, argsOf_getElem?]
  simp only [bareAtomOf, List.getElem?_map, Option.map_map]
  congr 1
  funext t
  simp only [Function.comp]
  rw [show varKey al ⟨a.r, _⟩ j { t with q := if t.q = .no then .no else .bare } = varKey al a j t from
    varKey_bare al a j t]

theorem cmpAtomIn_bare (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (a : Atom) : cmpAtomIn sp res (bareAtomOf a) = cmpAtomIn sp res a := by
  unfold cmpAtomIn
  rw [show subAtomIn sp (bareAtomOf a) = subAtomIn sp a from rfl]
  simp only [bareAtomOf, List.length_map]

theorem opIn_bare (sp : List (Words × Words)) (vt : Words → Bool) (a : Atom) (op : Op) :
    opIn sp vt (bareAtomOf a) op = opIn sp vt a op := rfl

theorem atomLegIn_bare (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (a : Atom) :
    atomLegIn sp res al ks (bareAtomOf a) = atomLegIn sp res al ks a := by
  unfold atomLegIn
  rw [argsOf_bare, show subAtomIn sp (bareAtomOf a) = subAtomIn sp a from rfl]
  rfl

theorem isLegIn_bare (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (na : Bool × Atom) :
    isLegIn sp vt res al ks (na.1, bareAtomOf na.2) = isLegIn sp vt res al ks na := by
  unfold isLegIn
  rw [argsOf_bare, show subAtomIn sp (bareAtomOf na.2) = subAtomIn sp na.2 from rfl,
    show ((bareAtomOf na.2).ts.any (·.val.isSome)) = na.2.ts.any (·.val.isSome) from by
      simp [bareAtomOf, List.any_map, Function.comp_def]]

theorem anteLegIn_bare (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (na : Bool × Atom) :
    anteLegIn sp vt res al ks (na.1, bareAtomOf na.2) = anteLegIn sp vt res al ks na := by
  unfold anteLegIn
  rw [isLegIn_bare, atomLegIn_bare]

theorem joinPartsIn_bare (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (as : List (Bool × Atom)) :
    joinPartsIn sp vt res al ks (as.map fun na => (na.1, bareAtomOf na.2)) = joinPartsIn sp vt res al ks as := by
  unfold joinPartsIn
  simp only [List.filterMap_map, List.filter_map, List.mapM_map, Function.comp_def, cmpAtomIn_bare, argsOf_bare,
    anteLegIn_bare, opIn_bare]

theorem snds_bare (path : List (Bool × Atom)) (c : Atom) :
    bareAtomOf c :: (path.map fun na => (na.1, bareAtomOf na.2)).map (·.2) = (c :: path.map (·.2)).map bareAtomOf := by
  simp only [List.map_map, List.map_cons, Function.comp_def]

theorem pathLinks_bare (sp : List (Words × Words)) (path : List (Bool × Atom)) (c : Atom) :
    pathLinks sp (path.map fun na => (na.1, bareAtomOf na.2)) (bareAtomOf c) = pathLinks sp path c := by
  unfold pathLinks
  rw [snds_bare, linksIn_bare]

theorem pathKeys_bare (sp : List (Words × Words)) (path : List (Bool × Atom)) (c : Atom) :
    pathKeys sp (path.map fun na => (na.1, bareAtomOf na.2)) (bareAtomOf c) = pathKeys sp path c := by
  unfold pathKeys
  rw [pathLinks_bare, snds_bare, keysOf_bare]

theorem partsOver_bare (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (path : List (Bool × Atom)) (c : Atom) :
    partsOver sp vt res al ks (path.map fun na => (na.1, bareAtomOf na.2)) (bareAtomOf c) =
      partsOver sp vt res al ks path c := by
  unfold partsOver
  simp only [cmpAtomIn_bare, argsOf_bare, joinPartsIn_bare, opIn_bare]

/-- Two paths compile to one join where they say the same roles bare. -/
theorem partsOver_same {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))}
    {path path' : List (Bool × Atom)} {c c' : Atom}
    (hp : path'.map (fun na => (na.1, bareAtomOf na.2)) = path.map fun na => (na.1, bareAtomOf na.2))
    (hc : bareAtomOf c' = bareAtomOf c) :
    partsOver sp vt res (pathLinks sp path' c') (pathKeys sp path' c') path' c' =
      partsOver sp vt res (pathLinks sp path c) (pathKeys sp path c) path c := by
  rw [← partsOver_bare, ← pathLinks_bare, ← pathKeys_bare, hp, hc, partsOver_bare, pathLinks_bare, pathKeys_bare]

/-! ### Telling a path twice -/

theorem keys_retoldAtom (seen : List (Words × Option Nat)) (a : Atom) :
    (retoldAtom seen a).ts.mapIdx (keyOf (retoldAtom seen a)) = a.ts.mapIdx (keyOf a) := by
  refine List.ext_getElem (by simp only [List.length_mapIdx, length_retoldAtom]) fun j h1 h2 => ?_
  have hj : j < a.ts.length := by simpa using h2
  rw [List.getElem_mapIdx, List.getElem_mapIdx, retoldAtom_get seen a j (by simpa using h1) hj]
  exact keyOf_tell a _ j _ _

theorem retoldAtom_retoldAtom (seen : List (Words × Option Nat)) (a : Atom) :
    retoldAtom seen (retoldAtom seen a) = retoldAtom seen a := by
  have hts : (retoldAtom seen (retoldAtom seen a)).ts = (retoldAtom seen a).ts := by
    refine List.ext_getElem (length_retoldAtom seen (retoldAtom seen a)) fun j h1 h2 => ?_
    have hj : j < a.ts.length := by rwa [length_retoldAtom] at h2
    have hk : knownAt seen (retoldAtom seen a) j ((retoldAtom seen a).ts[j]) = knownAt seen a j (a.ts[j]) := by
      unfold knownAt
      rw [keys_retoldAtom, retoldAtom_get seen a j h2 hj]
      exact congrArg _ (keyOf_tell a _ j _ _)
    rw [retoldAtom_get seen (retoldAtom seen a) j h1 h2, hk, retoldAtom_get seen a j h2 hj, tell_tell]
  exact congrArg (Atom.mk a.r) hts

theorem told_retold : ∀ (as : List (Bool × Atom)) (seen : List (Words × Option Nat)), told (retold seen as) = told as
  | [], _ => rfl
  | na :: as, seen => by
    have := told_retold as (seen ++ na.2.ts.mapIdx (keyOf na.2))
    simp only [told] at this
    simp only [told, retold, List.flatMap_cons, keys_retoldAtom, this]

theorem retold_retold : ∀ (as : List (Bool × Atom)) (seen : List (Words × Option Nat)),
    retold seen (retold seen as) = retold seen as
  | [], _ => rfl
  | na :: as, seen => by
    simp only [retold, retoldAtom_retoldAtom, keys_retoldAtom, retold_retold as]

/-- The sentence a test is named by compiles to that test, its name and all: told again the path and the comparison say
the same variables in the same words. -/
theorem comparisonOf_retold (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (modal : List Tok) (path : List (Bool × Atom))
    (c : Atom) :
    comparisonOf sp vt res modal (retold [] path) (retoldAtom (told path) c) = comparisonOf sp vt res modal path c := by
  have hn : comparisonText modal (retold [] path) (retoldAtom (told path) c) = comparisonText modal path c := by
    simp only [comparisonText, told_retold, retold_retold, retoldAtom_retoldAtom]
  unfold comparisonOf
  rw [hn, partsOver_same (bare_retolds path []) (bare_retold (told path) c)]

/-- The tokens a comparison is said in parse to the rule they are said of. -/
theorem parse_comparisonToks (S : Segmenter) (c : Atom) (as : List (Bool × Atom))
    (hthen : ∀ b ∈ as, .word "then" ∉ atomToks b.2) (hw : wf S (.drule false c as) = true) :
    parse S (comparisonToks c as) = some (.drule false c as) := by
  unfold comparisonToks
  split
  · rename_i a as
    split
    · rename_i hq
      exact parse_forEachIf S c a as hq hthen hw
    · exact parse_verbalize S _ hw
  · exact parse_verbalize S _ hw

/-- Whether a reading's text, an adjective or a noun of it, or its tail says a word. -/
def Says (w : String) (r : BReading) : Prop :=
  w ∈ r.head ∨ (∃ m ∈ r.mids, w ∈ m.1 ∨ w ∈ hyph m.2.1 ∨ w ∈ m.2.2) ∨ w ∈ r.tail

theorem says_of_toks {a : Atom} {w : String} (h : Tok.word w ∈ atomToks a) : Says w a.r := by
  have hq : ∀ q : Q, Tok.word w ∉ qToks q := fun q => by cases q <;> simp [qToks]
  have ht : ∀ t : Term, Tok.word w ∉ afterToks t := fun t => by
    unfold afterToks
    cases t.sub <;> cases t.val <;> simp
  simp only [atomToks, midToks, ws, List.mem_append, List.mem_flatMap, List.mem_map, Tok.word.injEq, exists_eq_right,
    hq, ht, false_or, or_false] at h
  rcases h with h | ⟨p, hp, h⟩ | h
  · exact .inl h
  · refine .inr (.inl ⟨p.1, (List.of_mem_zip hp).1, ?_⟩)
    simpa using h
  · exact .inr (.inr h)

theorem atomOK_retold (S : Segmenter) (seen : List (Words × Option Nat)) (a : Atom) :
    atomOK S (retoldAtom seen a) = atomOK S a := by
  simp [atomOK, retoldAtom]

theorem mem_retold : ∀ {as : List (Bool × Atom)} {seen : List (Words × Option Nat)} {na : Bool × Atom},
    na ∈ retold seen as → ∃ nb ∈ as, ∃ s, na = (nb.1, retoldAtom s nb.2)
  | [], _, _, h => by simp [retold] at h
  | nb :: as, seen, na, h => by
    rw [retold] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨nb, List.mem_cons_self, seen, rfl⟩
    · obtain ⟨nc, hc, s, rfl⟩ := mem_retold h
      exact ⟨nc, List.mem_cons_of_mem _ hc, s, rfl⟩

/-- A role retold is said bare, "some" or "that", or "no" where it was. -/
theorem q_retold {seen : List (Words × Option Nat)} {a : Atom} {t : Term} (h : t ∈ (retoldAtom seen a).ts) :
    ((t.q = .bare ∨ t.q = .some ∨ t.q = .that) ∨ t.q = .no ∧ ∃ u ∈ a.ts, u.q = .no) ∧
      (t.q = .some ∨ t.q = .that ∨ t.q = .no ∨ t.val.isSome = true) := by
  simp only [retoldAtom, List.mem_mapIdx] at h
  obtain ⟨j, hj, rfl⟩ := h
  rcases tell_q (knownAt seen a j (a.ts[j])) (a.ts[j]) with ⟨h1, h2⟩ | ⟨-, ⟨h2, hv⟩ | h2 | h2⟩
  · exact ⟨.inr ⟨h2, _, List.getElem_mem hj, h1⟩, .inr (.inr (.inl h2))⟩
  · exact ⟨.inl (.inl h2), .inr (.inr (.inr hv))⟩
  · exact ⟨.inl (.inr (.inr h2)), .inr (.inl h2)⟩
  · exact ⟨.inl (.inr (.inl h2)), .inl h2⟩

theorem unquantified_retold {a : Atom} (h : unquantified a = true) (seen : List (Words × Option Nat)) :
    unquantified (retoldAtom seen a) = true := by
  simp only [unquantified, List.all_eq_true] at h ⊢
  intro t ht
  rcases (q_retold ht).1 with (h1 | h1 | h1) | ⟨-, u, hu, h2⟩
  · rw [h1]
  · rw [h1]
  · rw [h1]
  · have := h u hu
    rw [h2] at this
    cases this

theorem drop_retold (seen : List (Words × Option Nat)) (a : Atom) (n : Nat) {t : Term}
    (h : t ∈ (retoldAtom seen a).ts.drop n) (hn : t.q = .no) : ∃ u ∈ a.ts.drop n, u.q = .no := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hj' : n + j < a.ts.length := by
    rw [List.length_drop, length_retoldAtom] at hj
    omega
  refine ⟨a.ts[n + j], ?_, ?_⟩
  · rw [← List.getElem_drop (h := by rw [List.length_drop]; omega)]
    exact List.getElem_mem _
  · rw [List.getElem_drop, retoldAtom_get seen a (n + j) (by rwa [length_retoldAtom]) hj'] at hn
    rcases tell_q (knownAt seen a (n + j) (a.ts[n + j])) (a.ts[n + j]) with ⟨h1, -⟩ | ⟨-, ⟨h2, -⟩ | h2 | h2⟩
    · exact h1
    all_goals rw [h2] at hn; cases hn

theorem anteOK_retold {na : Bool × Atom} (h : anteOK na = true) (seen : List (Words × Option Nat)) :
    anteOK (na.1, retoldAtom seen na.2) = true := by
  simp only [anteOK, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro t ht
    rcases (q_retold (List.mem_of_mem_drop ht)).1 with (h3 | h3 | h3) | ⟨h3, -⟩
    · rw [h3]
    · rw [h3]
    · rw [h3]
    · obtain ⟨u, hu, hq⟩ := drop_retold seen na.2 1 ht h3
      have := h1 u hu
      rw [hq] at this
      cases this
  · cases hts : na.2.ts with
    | nil => simp [retoldAtom, hts]
    | cons u us =>
      have hh : (retoldAtom seen na.2).ts.headD {} ∈ (retoldAtom seen na.2).ts := by
        cases hr : (retoldAtom seen na.2).ts with
        | nil => simp [retoldAtom, hts] at hr
        | cons v vs => exact List.mem_cons_self
      rcases (q_retold hh).1 with (h3 | h3 | h3) | ⟨h3, -⟩
      · rw [h3]
      · rw [h3]
      · rw [h3]
      · rw [h3]
        have hu : u.q = .no := by
          simp only [retoldAtom, hts, List.mapIdx_cons, List.headD_cons] at h3
          rcases tell_q (knownAt seen na.2 0 u) u with ⟨h1, -⟩ | ⟨-, ⟨h2, -⟩ | h2 | h2⟩
          · exact h1
          all_goals rw [h2] at h3; cases h3
        rw [hts, List.headD_cons, hu] at h2
        exact h2

/-- Told again, a comparison over its path is a sentence the grammar reads. -/
theorem wf_retold (S : Segmenter) {c : Atom} {path : List (Bool × Atom)} {seen : List (Words × Option Nat)}
    (hc : atomOK S c = true) (hu : unquantified c = true) (hp : path ≠ []) (ha : ∀ na ∈ path, atomOK S na.2 = true)
    (hn : ∀ na ∈ path, anteOK na = true) :
    wf S (.drule false (retoldAtom seen c) (retold [] path)) = true := by
  have hts : c.ts ≠ [] := fun e => by simp [atomOK, e] at hc
  have hb : (atomToks (retoldAtom seen c)).any bindTok = true := by
    have hu' := unquantified_retold hu seen
    cases hr : (retoldAtom seen c).ts with
    | nil => exact absurd (by simpa [retoldAtom] using hr) hts
    | cons t ts =>
      have ht : t ∈ (retoldAtom seen c).ts := by rw [hr]; exact List.mem_cons_self
      rw [List.any_eq_true]
      rcases (q_retold ht).2 with h | h | h | h
      · exact ⟨.kw .someKw, by simp [atomToks, hr, h, qToks], rfl⟩
      · exact ⟨.kw .that, by simp [atomToks, hr, h, qToks], rfl⟩
      · exact ⟨.kw .no, by simp [atomToks, hr, h, qToks], rfl⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
        exact ⟨.lit v, by simp [atomToks, hr, afterToks, hv], rfl⟩
  have hne : retold [] path ≠ [] := by
    cases path with
    | nil => exact absurd rfl hp
    | cons na as => simp [retold]
  simp only [wf, Bool.and_eq_true, List.all_eq_true, atomOK_retold, hc, hb, Bool.true_or, unquantified_retold hu,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, hne, not_false_eq_true, true_and, and_true]
  constructor
  · intro na h
    obtain ⟨nb, hb, s, rfl⟩ := mem_retold h
    rw [atomOK_retold]
    exact ha nb hb
  · intro na h
    obtain ⟨nb, hb, s, rfl⟩ := mem_retold h
    exact anteOK_retold (hn nb hb) s

/-- The sentence that names a test, read again, is its comparison over its path told in turn. -/
theorem parse_retold (S : Segmenter) {c : Atom} {path : List (Bool × Atom)} {seen : List (Words × Option Nat)}
    (hc : atomOK S c = true) (hu : unquantified c = true) (hp : path ≠ []) (ha : ∀ na ∈ path, atomOK S na.2 = true)
    (hn : ∀ na ∈ path, anteOK na = true) (hthen : ∀ na ∈ path, ¬Says "then" na.2.r) :
    parse S (comparisonToks (retoldAtom seen c) (retold [] path)) =
      some (.drule false (retoldAtom seen c) (retold [] path)) := by
  refine parse_comparisonToks S _ _ (fun na h hm => ?_) (wf_retold S hc hu hp ha hn)
  obtain ⟨nb, hb, s, rfl⟩ := mem_retold h
  exact hthen nb hb (show Says "then" (retoldAtom s nb.2).r from says_of_toks hm)

end Core.Join
