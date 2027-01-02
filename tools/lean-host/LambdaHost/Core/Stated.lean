import LambdaHost.Core.Counts
import LambdaHost.Core.Rebuild
/-!
WHAT A TEXT STATES, HELD AGAINST THE FACTS. A Proposition is a sentence that says a fact in the words of a reading
(metamodel/propositions.md), and the rules there say of which fact type it is and what it gives for each role. Whether it holds
is asked of the fact type's own facts, which a rule of the metamodel can't name. So each fact type that may be stated takes
rules of its own, made here from its reading and its uniqueness constraints:

  held: some fact of it has at each role what the Proposition gives for that role;
  contradicted at a role: some fact of it has what the Proposition gives at the roles of a uniqueness, and another value
  at that role, which is none of them;
  answered for a role: the Proposition asks for a value there, and some fact of it has at each other role what it gives.

An instance is what identifies it, so an entity type's role is joined to the value that the Proposition gives; a value is
compared by what it counts, so 19 and 19.00 are one price.
-/
namespace Core.Stated
open Verbalization (BReading Words Atom Term)

def subject : Words := ["Proposition"]

/-- `Fact Type may be stated`: what a model says of a fact type to have it held against statements. -/
def open_ : BReading := ⟨["Fact", "Type"], [], ["may", "be", "stated"]⟩

def kind : BReading := ⟨subject, [(["is", "of"], [], ["Fact", "Type"])], []⟩
def gives : BReading := ⟨subject, [(["gives"], [], ["Value"]), (["for"], [], ["Role"])], []⟩
def asks : BReading := ⟨subject, [(["is", "open", "for"], [], ["Role"])], []⟩
def answered : BReading := ⟨subject, [(["is", "answered", "by"], [], ["Value"]), (["for"], [], ["Role"])], []⟩
def held : BReading := ⟨subject, [], ["is", "held"]⟩
def against : BReading := ⟨subject, [(["is", "contradicted", "at"], [], ["Role"]), (["by"], [], ["Value"])], []⟩

/-- A fact type that may be stated: its name, its reading, and the roles of each uniqueness of it. -/
structure Statable where
  key : String
  reading : BReading
  once : List (List Nat)
deriving Repr

/-- The j-th role of a fact type, as the metamodel names it. -/
def role (k : String) (j : Nat) : Term := { val := some s!"{k}.{j + 1}" }

def those (j : Nat) : Term := { q := .that, sub := some (j + 1) }

/-- `that Proposition gives some Value1 for Role 'F.1'`. -/
def Statable.given (s : Statable) (j : Nat) : Atom := ⟨gives, [{ q := .that }, { q := .some, sub := some (j + 1) }, role s.key j]⟩

/-- `some Plan1 costs some Monthly Price2`. -/
def Statable.fact (s : Statable) : Atom := ⟨s.reading, (Counts.rolesOf s.reading).map fun j => { q := .some, sub := some (j + 1) }⟩

/-- `that Plan1 is identified by that Value1`, and of a value type `that Monthly Price2 is equal to that Value2`. -/
def Statable.same (value : Words → Bool) (s : Statable) (j : Nat) : Atom :=
  let n := Join.nounAt s.reading j
  ⟨⟨n, [(if value n then ["is", "equal", "to"] else ["is", "identified", "by"], [], ["Value"])], []⟩, [those j, those j]⟩

/-- `that Proposition is of Fact Type 'F'`. -/
def Statable.of (s : Statable) : Atom := ⟨kind, [{ q := .that }, { val := some s.key }]⟩

def said (as : List Atom) : List (Bool × Atom) := as.map (false, ·)

/-- That a Proposition is held. -/
def Statable.holds (value : Words → Bool) (s : Statable) : Verbalization.Obj :=
  let js := Counts.rolesOf s.reading
  .drule false ⟨held, [{}]⟩ (said (s.of :: js.map s.given ++ s.fact :: js.map (s.same value)))

/-- That one is contradicted at the j-th role by what the store holds there, where at most one fact has what it gives at the roles us. -/
def Statable.contradicts (value : Words → Bool) (s : Statable) (us : List Nat) (j : Nat) : Verbalization.Obj :=
  let n := Join.nounAt s.reading j
  let other := (Counts.rolesOf s.reading).length + 1
  let its : Term := { q := .that, sub := some other }
  -- an instance is not compared, but what identifies it is
  let differs : Atom := if value n then ⟨⟨n, [(["is", "not", "equal", "to"], [], ["Value"])], []⟩, [those j, those j]⟩
    else ⟨⟨["Value"], [(["is", "not", "equal", "to"], [], ["Value"])], []⟩, [its, those j]⟩
  .drule false ⟨against, [{}, role s.key j, { sub := some other }]⟩
    (said (s.of :: us.map s.given ++ s.given j :: s.fact :: us.map (s.same value) ++
      [⟨⟨n, [(["is", "identified", "by"], [], ["Value"])], []⟩, [those j, its]⟩, differs]))

/-- That one which asks for a value at the j-th role is answered by what a fact has there that has what it gives at each other. -/
def Statable.tells (value : Words → Bool) (s : Statable) (j : Nat) : Verbalization.Obj :=
  let others := (Counts.rolesOf s.reading).filter (· != j)
  .drule false ⟨answered, [{}, { sub := some (j + 1) }, role s.key j]⟩
    (said (s.of :: others.map s.given ++ ⟨asks, [{ q := .that }, role s.key j]⟩ :: s.fact :: others.map (s.same value) ++
      [⟨⟨Join.nounAt s.reading j, [(["is", "identified", "by"], [], ["Value"])], []⟩, [those j, those j]⟩]))

/-- The rules that a fact type takes that may be stated. -/
def Statable.rules (value : Words → Bool) (s : Statable) : List Verbalization.Obj :=
  s.holds value :: (Counts.rolesOf s.reading).flatMap fun j =>
    s.tells value j :: (s.once.filter fun us => !us.isEmpty && !us.contains j).map fun us => s.contradicts value us j

/-- The fact types that a model says may be stated, each named by its key or in the words of a reading of it. -/
def statable (nm : Named) (as : List (BReading × BReading)) (objs : List Verbalization.Obj) : List Statable :=
  let names := objs.filterMap fun
    | .fact r [k] => if r == open_ then some k else none
    | _ => none
  if names.isEmpty then [] else
  let ds := Core.declared objs
  let keyed := ds.filterMap fun r => match resolveIn nm as r with
    | some (k, none) => some (k, r)
    | _ => none
  let once := byKey Prod.fst (objs.flatMap (ucOfD nm as))
  names.eraseDups.filterMap fun k =>
    (keyed.find? fun (k', r) => k' == k || (Bootstrap.referredBy r.words).contains k).map fun (k, r) =>
      ⟨k, r, ((once.getD k []).map (·.2)).eraseDups⟩

/-- Each rule with the sentence that says it. -/
def rulesOf (value : Words → Bool) (ss : List Statable) : List (String × Verbalization.Obj) :=
  (ss.flatMap (·.rules value)).map fun o => ("* " ++ Join.sentenceText (Verbalization.verbalize o), o)

/-! ## What the rules derive -/

/-- The variable that a fact's value at the j-th role is, and the one that the Proposition's is: of an instance one and the same. -/
def heldAt (j : Nat) : Nat := 2 * j + 1
def givenAt (values : Nat → Bool) (j : Nat) : Nat := if values j then 2 * j + 2 else 2 * j + 1

def legOf (k : String) : Join.Leg := { ft := "PropositionIsOfFactType", args := [.var 0, .val k] }
def legGiven (values : Nat → Bool) (k : String) (j : Nat) : Join.Leg :=
  { ft := "PropositionGivesValueForRole", args := [.var 0, .var (givenAt values j), .val s!"{k}.{j + 1}"] }
def legFact (k : String) (n : Nat) : Join.Leg := { ft := k, args := (List.range n).map fun j => .var (heldAt j) }

/-- The rule holds as a join, over a fact type of n roles whose j-th is a value type's where values j. -/
def holdsJ (values : Nat → Bool) (k : String) (n : Nat) : Join.JRule :=
  { head := "PropositionIsHeld", out := [.var 0]
    legs := legOf k :: (List.range n).map (legGiven values k) ++ [legFact k n]
    cmps := ((List.range n).filter values).map fun j => { op := .eq, a := .var (heldAt j), b := .var (givenAt values j) } }

/-- What a fact has at a role is what is stated there. -/
def Same (values : Nat → Bool) (j : Nat) (x v : String) : Prop := if values j then Join.holds .eq x v = true else x = v

theorem zero_odd (values : Nat → Bool) (j : Nat) : heldAt j ≠ 0 ∧ givenAt values j ≠ 0 := by
  unfold heldAt givenAt; split <;> omega

/-- **A Proposition is held by a fact type's rule exactly where it is of that fact type and some fact has at each role what it gives.** -/
theorem held_iff (values : Nat → Bool) (k : String) (n : Nat) (P : List Fact) (p : String) :
    ("PropositionIsHeld", [p]) ∈ Join.derive P (holdsJ values k n) ↔
      ("PropositionIsOfFactType", [p, k]) ∈ P ∧ ∃ x v : Nat → String, (k, (List.range n).map x) ∈ P ∧
        ∀ j < n, ("PropositionGivesValueForRole", [p, v j, s!"{k}.{j + 1}"]) ∈ P ∧ Same values j (x j) (v j) := by
  have pos : Join.Positive (holdsJ values k n) := by
    intro l hl
    simp only [holdsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨j, _, rfl⟩ | rfl <;> rfl
  have safe : Join.Safe (holdsJ values k n) := by
    constructor
    · intro i hi
      refine ⟨legOf k, by simp [holdsJ], ?_⟩
      simpa [holdsJ, Join.vars, legOf] using hi
    · intro c hc i hi
      simp only [holdsJ, List.mem_map, List.mem_filter, List.mem_range] at hc
      obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hc
      simp only [Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨legFact k n, by simp [holdsJ], by simp only [Join.vars, legFact, List.mem_filterMap, List.mem_map, List.mem_range]; exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩⟩
      · exact ⟨legGiven values k j, by simp [holdsJ]; exact .inr (.inl ⟨j, hj, rfl⟩), by simp [Join.vars, legGiven]⟩
  rw [Join.mem_derive pos safe]
  constructor
  · rintro ⟨σ, legs, cmps, e⟩
    have hp : p = σ 0 := by simpa [holdsJ, Join.ev] using e
    subst hp
    have l1 := legs (legOf k) (by simp [holdsJ])
    have l2 := legs (legFact k n) (by simp [holdsJ])
    refine ⟨by simpa [legOf, Join.ev] using l1, fun j => σ (heldAt j), fun j => σ (givenAt values j), ?_, fun j hj => ⟨?_, ?_⟩⟩
    · simpa [legFact, Join.ev, Function.comp_def] using l2
    · simpa [legGiven, Join.ev] using legs (legGiven values k j) (by simp [holdsJ]; exact .inr (.inl ⟨j, hj, rfl⟩))
    · unfold Same
      split
      · next h =>
        have := cmps { op := .eq, a := .var (heldAt j), b := .var (givenAt values j) } (by simp [holdsJ]; exact ⟨j, ⟨hj, h⟩, rfl, rfl⟩)
        simpa [Join.ev] using this
      · next h => simp [heldAt, givenAt, h]
  · rintro ⟨of_, x, v, fact, each⟩
    refine ⟨fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1), ?_, ?_, ?_⟩
    · intro l hl
      simp only [holdsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | ⟨j, hj, rfl⟩ | rfl
      · simpa [legOf, Join.ev] using of_
      · obtain ⟨g, s⟩ := each j hj
        unfold Same at s
        by_cases h : values j = true
        · have a : (2 * j + 2) % 2 = 0 := by omega
          have b : (2 * j + 2) / 2 - 1 = j := by omega
          simpa [legGiven, Join.ev, givenAt, h, a, b] using g
        · have a : (2 * j + 1) % 2 = 1 := by omega
          have b : (2 * j + 1) / 2 = j := by omega
          rw [ite_eq_right h] at s
          simpa [legGiven, Join.ev, givenAt, h, a, b, s] using g
      · have : (legFact k n).args.map (Join.ev fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) = (List.range n).map x := by
          simp only [legFact, List.map_map]
          refine List.map_congr_left fun j _ => ?_
          have a : (2 * j + 1) % 2 = 1 := by omega
          have b : (2 * j + 1) / 2 = j := by omega
          simp [Join.ev, heldAt, a, b]
        rw [this]; exact fact
    · intro c hc
      simp only [holdsJ, List.mem_map, List.mem_filter, List.mem_range] at hc
      obtain ⟨j, ⟨hj, h⟩, rfl⟩ := hc
      have s := (each j hj).2
      rw [Same, ite_eq_left h] at s
      have a : (2 * j + 2) % 2 = 0 := by omega
      have b : (2 * j + 2) / 2 - 1 = j := by omega
      have a' : (2 * j + 1) % 2 = 1 := by omega
      have b' : (2 * j + 1) / 2 = j := by omega
      simpa [Join.ev, heldAt, givenAt, h, a, b, a', b'] using s
    · simp [holdsJ, Join.ev]

/-- The rule contradicts as a join: at the j-th role, where no two facts agree at the roles us. -/
def contradictsJ (values : Nat → Bool) (k : String) (n : Nat) (us : List Nat) (j : Nat) : Join.JRule :=
  { head := "PropositionIsContradictedAtRoleByValue", out := [.var 0, .val s!"{k}.{j + 1}", .var (heldAt j)]
    legs := legOf k :: us.map (legGiven values k) ++
      [{ ft := "PropositionGivesValueForRole", args := [.var 0, .var (2 * j + 2), .val s!"{k}.{j + 1}"] }, legFact k n]
    cmps := (us.filter values).map (fun u => { op := .eq, a := .var (heldAt u), b := .var (givenAt values u) }) ++
      [{ op := .ne, a := .var (heldAt j), b := .var (2 * j + 2) }] }

/-- **A Proposition is contradicted at a role exactly where it is of that fact type and some fact has what it gives at the roles of a
uniqueness, and another value at that role**, which the rule names. -/
theorem against_iff (values : Nat → Bool) (k : String) (n : Nat) (us : List Nat) (j : Nat) (hj : j < n) (hus : ∀ u ∈ us, u < n ∧ u ≠ j) (P : List Fact) (p r y : String) :
    ("PropositionIsContradictedAtRoleByValue", [p, r, y]) ∈ Join.derive P (contradictsJ values k n us j) ↔
      r = s!"{k}.{j + 1}" ∧ ("PropositionIsOfFactType", [p, k]) ∈ P ∧ ∃ x v : Nat → String, (k, (List.range n).map x) ∈ P ∧ y = x j ∧
        (∀ u ∈ us, ("PropositionGivesValueForRole", [p, v u, s!"{k}.{u + 1}"]) ∈ P ∧ Same values u (x u) (v u)) ∧
        ("PropositionGivesValueForRole", [p, v j, s!"{k}.{j + 1}"]) ∈ P ∧ Join.holds .ne (x j) (v j) = true := by
  have inFact : ∀ i < n, heldAt i ∈ Join.vars (legFact k n).args := fun i hi => by
    simp only [Join.vars, legFact, List.mem_filterMap, List.mem_map, List.mem_range]; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have pos : Join.Positive (contradictsJ values k n us j) := by
    intro l hl
    simp only [contradictsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have safe : Join.Safe (contradictsJ values k n us j) := by
    constructor
    · intro i hi
      simp only [contradictsJ, Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨legOf k, by simp [contradictsJ], by simp [Join.vars, legOf]⟩
      · exact ⟨legFact k n, by simp [contradictsJ], inFact j hj⟩
    · intro c hc i hi
      simp only [contradictsJ, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨u, ⟨hu, _⟩, rfl⟩ | rfl <;> simp only [Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
        rcases hi with rfl | rfl
      · exact ⟨legFact k n, by simp [contradictsJ], inFact u (hus u hu).1⟩
      · exact ⟨legGiven values k u, by simp [contradictsJ]; exact .inr (.inl ⟨u, hu, rfl⟩), by simp [Join.vars, legGiven]⟩
      · exact ⟨legFact k n, by simp [contradictsJ], inFact j hj⟩
      · exact ⟨{ ft := "PropositionGivesValueForRole", args := [.var 0, .var (2 * j + 2), .val s!"{k}.{j + 1}"] }, by simp [contradictsJ], by simp [Join.vars]⟩
  rw [Join.mem_derive pos safe]
  constructor
  · rintro ⟨σ, legs, cmps, e⟩
    have e : p = σ 0 ∧ r = s!"{k}.{j + 1}" ∧ y = σ (heldAt j) := by simpa [contradictsJ, Join.ev] using e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have l1 := legs (legOf k) (by simp [contradictsJ])
    have l2 := legs (legFact k n) (by simp [contradictsJ])
    have l3 := legs { ft := "PropositionGivesValueForRole", args := [.var 0, .var (2 * j + 2), .val s!"{k}.{j + 1}"] } (by simp [contradictsJ])
    have c3 := cmps { op := .ne, a := .var (heldAt j), b := .var (2 * j + 2) } (by simp [contradictsJ])
    refine ⟨rfl, by simpa [legOf, Join.ev] using l1, fun i => σ (heldAt i), fun i => if i = j then σ (2 * j + 2) else σ (givenAt values i), ?_, rfl, fun u hu => ?_, ?_, ?_⟩
    · simpa [legFact, Join.ev, Function.comp_def] using l2
    · have l := legs (legGiven values k u) (by simp [contradictsJ]; exact .inr (.inl ⟨u, hu, rfl⟩))
      refine ⟨by simpa [legGiven, Join.ev, (hus u hu).2] using l, ?_⟩
      unfold Same
      simp only [(hus u hu).2, ite_false]
      split
      · next h =>
        have := cmps { op := .eq, a := .var (heldAt u), b := .var (givenAt values u) } (by simp [contradictsJ]; exact ⟨u, ⟨hu, h⟩, rfl, rfl⟩)
        simpa [Join.ev] using this
      · next h => simp [heldAt, givenAt, h]
    · simpa [Join.ev] using l3
    · simpa [Join.ev] using c3
  · rintro ⟨rfl, of_, x, v, fact, rfl, each, gives_, other⟩
    have odd : ∀ i, (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) (2 * i + 1) = x i := fun i => by
      have a : (2 * i + 1) % 2 = 1 := by omega
      have b : (2 * i + 1) / 2 = i := by omega
      simp only [a, b]; simp
    have even : ∀ i, (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) (2 * i + 2) = v i := fun i => by
      have a : (2 * i + 2) % 2 = 0 := by omega
      simp [a]
    have zero : (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) 0 = p := by simp
    generalize (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) = σ at odd even zero
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro l hl
      simp only [contradictsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | ⟨u, hu, rfl⟩ | rfl | rfl
      · simpa [legOf, Join.ev, zero] using of_
      · obtain ⟨g, s⟩ := each u hu
        unfold Same at s
        by_cases h : values u = true
        · simpa [legGiven, Join.ev, givenAt, h, zero, even] using g
        · rw [ite_eq_right h] at s
          simpa [legGiven, Join.ev, givenAt, h, zero, odd, s] using g
      · simpa [Join.ev, zero, even] using gives_
      · have : (legFact k n).args.map (Join.ev σ) = (List.range n).map x := by
          simp only [legFact, List.map_map]
          exact List.map_congr_left fun i _ => by simp [Join.ev, heldAt, odd]
        rw [this]; exact fact
    · intro c hc
      simp only [contradictsJ, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨u, ⟨hu, h⟩, rfl⟩ | rfl
      · have s := (each u hu).2
        rw [Same, ite_eq_left h] at s
        simpa [Join.ev, heldAt, givenAt, h, odd, even] using s
      · simpa [Join.ev, heldAt, odd, even] using other
    · simp [contradictsJ, Join.ev, heldAt, odd, zero]

/-- The rule answers as a join: for the j-th role. -/
def tellsJ (values : Nat → Bool) (k : String) (n j : Nat) : Join.JRule :=
  let others := (List.range n).filter (· != j)
  { head := "PropositionIsAnsweredByValueForRole", out := [.var 0, .var (heldAt j), .val s!"{k}.{j + 1}"]
    legs := legOf k :: others.map (legGiven values k) ++ [{ ft := "PropositionIsOpenForRole", args := [.var 0, .val s!"{k}.{j + 1}"] }, legFact k n]
    cmps := (others.filter values).map fun u => { op := .eq, a := .var (heldAt u), b := .var (givenAt values u) } }

/-- **A Proposition is answered for a role by a value exactly where it is of that fact type and asks for a value there, and some fact has that value there and at each
other role what the Proposition gives.** -/
theorem answered_iff (values : Nat → Bool) (k : String) (n j : Nat) (hj : j < n) (P : List Fact) (p y r : String) :
    ("PropositionIsAnsweredByValueForRole", [p, y, r]) ∈ Join.derive P (tellsJ values k n j) ↔
      r = s!"{k}.{j + 1}" ∧ ("PropositionIsOfFactType", [p, k]) ∈ P ∧ ("PropositionIsOpenForRole", [p, r]) ∈ P ∧
        ∃ x v : Nat → String, (k, (List.range n).map x) ∈ P ∧ y = x j ∧
          ∀ u < n, u ≠ j → ("PropositionGivesValueForRole", [p, v u, s!"{k}.{u + 1}"]) ∈ P ∧ Same values u (x u) (v u) := by
  have inFact : ∀ i < n, heldAt i ∈ Join.vars (legFact k n).args := fun i hi => by
    simp only [Join.vars, legFact, List.mem_filterMap, List.mem_map, List.mem_range]; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have other : ∀ u, u ∈ (List.range n).filter (· != j) ↔ u < n ∧ u ≠ j := fun u => by simp
  have pos : Join.Positive (tellsJ values k n j) := by
    intro l hl
    simp only [tellsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨_, _, rfl⟩ | rfl | rfl <;> rfl
  have mine : ∀ u < n, u ≠ j → legGiven values k u ∈ (tellsJ values k n j).legs := fun u hu ne => by
    simp only [tellsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl ⟨u, (other u).mpr ⟨hu, ne⟩, rfl⟩)
  have safe : Join.Safe (tellsJ values k n j) := by
    constructor
    · intro i hi
      simp only [tellsJ, Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨legOf k, by simp [tellsJ], by simp [Join.vars, legOf]⟩
      · exact ⟨legFact k n, by simp [tellsJ], inFact j hj⟩
    · intro c hc i hi
      simp only [tellsJ, List.mem_map, List.mem_filter (p := values), other] at hc
      obtain ⟨u, ⟨⟨hu, ne⟩, _⟩, rfl⟩ := hc
      simp only [Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨legFact k n, by simp [tellsJ], inFact u hu⟩
      · exact ⟨legGiven values k u, mine u hu ne, by simp [Join.vars, legGiven]⟩
  rw [Join.mem_derive pos safe]
  constructor
  · rintro ⟨σ, legs, cmps, e⟩
    have e : p = σ 0 ∧ y = σ (heldAt j) ∧ r = s!"{k}.{j + 1}" := by simpa [tellsJ, Join.ev] using e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have l1 := legs (legOf k) (by simp [tellsJ])
    have l2 := legs (legFact k n) (by simp [tellsJ])
    have l3 := legs { ft := "PropositionIsOpenForRole", args := [.var 0, .val s!"{k}.{j + 1}"] } (by simp [tellsJ])
    refine ⟨rfl, by simpa [legOf, Join.ev] using l1, by simpa [Join.ev] using l3, fun i => σ (heldAt i), fun i => σ (givenAt values i), ?_, rfl, fun u hu ne => ⟨?_, ?_⟩⟩
    · simpa [legFact, Join.ev, Function.comp_def] using l2
    · simpa [legGiven, Join.ev] using legs _ (mine u hu ne)
    · unfold Same
      split
      · next h =>
        have := cmps { op := .eq, a := .var (heldAt u), b := .var (givenAt values u) } (by
          simp only [tellsJ, List.mem_map]; exact ⟨u, List.mem_filter.mpr ⟨(other u).mpr ⟨hu, ne⟩, h⟩, rfl⟩)
        simpa [Join.ev] using this
      · next h => simp [heldAt, givenAt, h]
  · rintro ⟨rfl, of_, open_, x, v, fact, rfl, each⟩
    have odd : ∀ i, (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) (2 * i + 1) = x i := fun i => by
      have a : (2 * i + 1) % 2 = 1 := by omega
      have b : (2 * i + 1) / 2 = i := by omega
      simp only [a, b]; simp
    have even : ∀ i, (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) (2 * i + 2) = v i := fun i => by
      have a : (2 * i + 2) % 2 = 0 := by omega
      simp [a]
    have zero : (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) 0 = p := by simp
    generalize (fun i => if i = 0 then p else if i % 2 = 1 then x (i / 2) else v (i / 2 - 1)) = σ at odd even zero
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro l hl
      simp only [tellsJ, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | ⟨u, hu, rfl⟩ | rfl | rfl
      · simpa [legOf, Join.ev, zero] using of_
      · obtain ⟨hu, ne⟩ := (other u).mp hu
        obtain ⟨g, s⟩ := each u hu ne
        unfold Same at s
        by_cases h : values u = true
        · simpa [legGiven, Join.ev, givenAt, h, zero, even] using g
        · rw [ite_eq_right h] at s
          simpa [legGiven, Join.ev, givenAt, h, zero, odd, s] using g
      · simpa [Join.ev, zero] using open_
      · have : (legFact k n).args.map (Join.ev σ) = (List.range n).map x := by
          simp only [legFact, List.map_map]
          exact List.map_congr_left fun i _ => by simp [Join.ev, heldAt, odd]
        rw [this]; exact fact
    · intro c hc
      simp only [tellsJ, List.mem_map, List.mem_filter (p := values), other] at hc
      obtain ⟨u, ⟨⟨hu, ne⟩, h⟩, rfl⟩ := hc
      have s := (each u hu ne).2
      rw [Same, ite_eq_left h] at s
      simpa [Join.ev, heldAt, givenAt, h, odd, even] using s
    · simp [tellsJ, Join.ev, heldAt, odd, zero]

/-! ## The rules made are the ones proved

The compile makes the rules as sentences, and reads them as it does any other. For fact types of each form, their joins are
the ones whose meaning stands above, but for the numbers of their variables. -/

/-- A rule with its variables numbered as they come in its legs. -/
private def numbered (r : Join.JRule) : Join.JRule :=
  let order := (r.legs.flatMap fun l => Join.vars l.args).eraseDups
  let arg : Join.Arg → Join.Arg
    | .var i => .var (order.idxOf i)
    | .val v => .val v
  { r with out := r.out.map arg, legs := r.legs.map fun l => { l with args := l.args.map arg }, cmps := r.cmps.map fun c => { c with a := arg c.a, b := arg c.b } }

/-- Fact types of one, two and three roles, of instances and of values, with what the metamodel says of a Proposition. -/
private def sampled : List Verbalization.Obj :=
  [.entityType ["Plan"] "Name", .entityType ["Region"] "Name", .valueType ["Monthly", "Price"], .valueType ["Value"],
   .entityType subject "Statement", .entityType ["Fact", "Type"] "", .entityType ["Role"] "",
   .factType kind true, .factType gives true, .factType asks true, .factType answered true, .factType held true, .factType against true]

private def samples : List (Statable × List Bool) :=
  [(⟨"PlanIsOpen", ⟨["Plan"], [], ["is", "open"]⟩, []⟩, [false]),
   (⟨"PlanCostsMonthlyPrice", ⟨["Plan"], [(["costs"], [], ["Monthly", "Price"])], []⟩, [[0]]⟩, [false, true]),
   (⟨"PlanReplacesPlan", ⟨["Plan"], [(["replaces"], [], ["Plan"])], []⟩, [[0], [1]]⟩, [false, false]),
   (⟨"PlanIsSoldInRegionAtMonthlyPrice", ⟨["Plan"], [(["is", "sold", "in"], [], ["Region"]), (["at"], [], ["Monthly", "Price"])], []⟩, [[0, 1]]⟩, [false, false, true])]

private def price (n : Words) : Bool := n == ["Monthly", "Price"]

/-- The joins of a fact type's rules whose meaning is proved above. -/
private def joins (s : Statable) (values : List Bool) : List Join.JRule :=
  let n := values.length
  let v := fun j => values.getD j false
  holdsJ v s.key n :: (List.range n).flatMap fun j =>
    tellsJ v s.key n j :: (s.once.filter fun us => !us.contains j).map fun us => contradictsJ v s.key n us j

private def made (s : Statable) : List Join.JRule :=
  (s.rules price).filterMap fun o => (Join.jruleOf (sampled ++ samples.map fun p => .factType p.1.reading false) o).map (·.2)

#guard samples.all fun (s, v) => (made s).length > 0 && (made s).map numbered == (joins s v).map numbered
-- And none of them compares what is no value.
#guard (Core.comparisonFaults (sampled ++ samples.flatMap fun p => .factType p.1.reading false :: p.1.rules price)).isEmpty

end Core.Stated
