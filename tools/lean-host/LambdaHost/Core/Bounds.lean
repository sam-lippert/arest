import LambdaHost.Core.Counts
/-!
WHICH VALUES ARE POSSIBLE. A value constraint says which values an object type or a role may have, one by one or from a
least to a greatest (Halpin 2001, section 6.3). Those said one by one are facts of a relation, which a value is in or not
(Readings.valTest). No relation lists the values of a range, so a sentence that says one is read as what it says of a
value that is not possible: that it is none of those said one by one, and is below the least or above the greatest of
each range (outside). `The possible values of Score are 0, at least 10 to at most 20` says that it is impossible that some
Person reached some Score and that Score is not equal to 0 and that Score is less than 10, and the same of a Score greater
than 20. Those tests find a fact exactly where its value is none of the possible ones (possible_tests).
-/
namespace Core.Bounds
open Verbalization (Words BReading Atom)
open Wording (Item)
open Counts (after)

/-- Values that comparisons hold of, each of them. -/
abbrev Values := List (Join.Op × String)

/-- Whether a value is one of those. -/
def Values.has (vs : Values) (x : String) : Bool := vs.all fun c => Join.holds c.1 x c.2

/-- The values that are none of several: those that one comparison of each fails of. -/
def outside : List Values → List Values
  | [] => [[]]
  | v :: vs => v.flatMap fun c => (outside vs).map ((c.1.not, c.2) :: ·)

/-- **A value is outside exactly where it is none of the possible ones.** -/
theorem has_outside (x : String) : ∀ vs : List Values, (∃ o ∈ outside vs, o.has x = true) ↔ ∀ v ∈ vs, v.has x = false
  | [] => by simp [outside, Values.has]
  | v :: vs => by
    rw [List.forall_mem_cons, ← has_outside x vs]
    simp only [outside, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hm, o, ho, rfl⟩, h⟩
      simp only [Values.has, List.all_cons, Bool.and_eq_true, Join.holds_not, Bool.not_eq_true'] at h
      refine ⟨Bool.eq_false_iff.mpr fun hv => ?_, o, ho, h.2⟩
      rw [List.all_eq_true.mp hv c hm] at h
      exact absurd h.1 (by decide)
    · rintro ⟨hv, o, ho, h⟩
      obtain ⟨c, hm, hf⟩ := List.all_eq_false.mp hv
      refine ⟨_, ⟨c, hm, o, ho, rfl⟩, ?_⟩
      simp only [Values.has, List.all_cons, Bool.and_eq_true, Join.holds_not, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr hf, h⟩

/-- The test that no fact of k, each of n values, has a value at the role j that these comparisons hold of. -/
def boundTest (k : String) (n j : Nat) (o : Values) : Join.JRule :=
  { head := k, out := (List.range n).map .var, legs := [{ ft := k, args := (List.range n).map .var }]
    cmps := o.map fun c => { op := c.1, a := .var j, b := .val c.2 } }

/-- **The tests find nothing exactly where every value at the role is possible.** -/
theorem possible_tests {P : List Fact} {k : String} {n j : Nat} (har : ∀ v, (k, v) ∈ P → v.length = n) (hj : j < n)
    (vs : List Values) : (∀ o ∈ outside vs, ∀ f, f ∉ Join.derive P (boundTest k n j o)) ↔
      ∀ v, (k, v) ∈ P → ∃ w ∈ vs, w.has (v.getD j "") = true := by
  have found : ∀ (o : Values) (f : Fact), f ∈ Join.derive P (boundTest k n j o) ↔
      ∃ v, (k, v) ∈ P ∧ o.has (v.getD j "") = true ∧ f = (k, v) := by
    intro o f
    rw [Counts.mem_one (q := boundTest k n j o) rfl
      (by simp [boundTest, Join.vars, List.filterMap_map, Function.comp_def])
      (by
        intro c hc i hi
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc
        simp only [Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hi
        exact hi ▸ hj)]
    constructor
    · rintro ⟨v, hv, hs, hc, rfl⟩
      refine ⟨v, hs, List.all_eq_true.mpr fun c hm => ?_, congrArg (Prod.mk k) ?_⟩
      · exact hc { op := c.1, a := .var j, b := .val c.2 } (List.mem_map_of_mem hm)
      · refine Eq.trans ?_ (range_getD hv)
        simp [boundTest, Function.comp_def, Join.ev]
    · rintro ⟨v, hs, hc, rfl⟩
      refine ⟨v, har v hs, hs, fun _ h => ?_, congrArg (Prod.mk k) ?_⟩
      · obtain ⟨c, hm, rfl⟩ := List.mem_map.mp h
        exact List.all_eq_true.mp hc c hm
      · refine Eq.trans (range_getD (har v hs)).symm ?_
        simp [boundTest, Function.comp_def, Join.ev]
  constructor
  · intro h v hv
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨o, ho, hx⟩ := (has_outside (v.getD j "") vs).mpr fun w hw => Bool.eq_false_iff.mpr fun h => hn ⟨w, hw, h⟩
    exact h o ho _ ((found o _).mpr ⟨v, hv, hx, rfl⟩)
  · intro h o ho f hf
    obtain ⟨v, hv, hx, -⟩ := (found o f).mp hf
    obtain ⟨w, hw, hp⟩ := h v hv
    rw [(has_outside _ vs).mp ⟨o, ho, hx⟩ w hw] at hp
    cases hp

/-- **A data type is the possible values of whatever has it**: the tests find nothing exactly where every value at the role
is one of its constants. -/
theorem typed_tests {P : List Fact} {k : String} {n j : Nat} (har : ∀ v, (k, v) ∈ P → v.length = n) (hj : j < n) (t : String) :
    (∀ o ∈ outside [[(.typed, t)]], ∀ f, f ∉ Join.derive P (boundTest k n j o)) ↔
      ∀ v, (k, v) ∈ P → DataTypes.ofType t (v.getD j "") = true := by
  rw [possible_tests har hj]
  simp [Values.has, Join.holds]

/-! ### As NORMA says them -/

/-- How a comparison is said. -/
def says : Join.Op → Words
  | .lt => ["is", "less", "than"]
  | .le => ["is", "less", "than", "or", "equal", "to"]
  | .gt => ["is", "greater", "than"]
  | .ge => ["is", "greater", "than", "or", "equal", "to"]
  | .eq => ["is", "equal", "to"]
  | .ne => ["is", "not", "equal", "to"]
  | .same => ["is", "the", "same", "as"]
  | .other => ["is", "different", "from"]
  | .typed => ["is", "of", "data", "type"]
  | .untyped => ["is", "not", "of", "data", "type"]

theorem cmpVerb_says (op : Join.Op) : Join.cmpVerb (says op) = some op := by cases op <;> rfl

/-- That the values at a role are possible ones, as sentences: that no fact has one that is outside. -/
def tests (duty : Bool) (vs : List Values) : BReading × Nat → List Verbalization.Obj
  | (r, j) => (outside vs).map fun o => .impossible duty
    (⟨r, (Counts.rolesOf r).map fun i => { q := .some, sub := some (i + 1) }⟩ :: o.map fun (op, v) =>
      ⟨⟨Join.nounAt r j, [(says op, [], Join.nounAt r j)], []⟩, [Counts.that j, { val := some v }]⟩)

/-- That the values at a role are constants of a data type, as the sentences that test it: none where every text is one. -/
def typed (t : String) (role : BReading × Nat) : List Verbalization.Obj :=
  if (DataTypes.shapeOf t).isSome then tests false [[(.typed, t)]] role else []

/-- A value as it is said: quoted, or a number or a date. -/
def value : Item → Option String
  | .lit v => some v
  | .w s => if ((s.toList.dropWhile (· == '-')).head?.map Char.isDigit).getD false then some s else none
  | _ => none

/-- Values in brackets, from the first to the last, each of them possible beside a square one: `[20..270]`, `(0..50]`. -/
def inBrackets (s : String) : Option Values :=
  match s.splitOn "..", s.toList.head?, s.toList.getLast? with
  | [a, b], some l, some m =>
    if (l == '[' || l == '(') && (m == ']' || m == ')') then
      some ([(if l == '[' then .ge else .gt, (a.drop 1).toString), (if m == ']' then .le else .lt, (b.dropEnd 1).toString)].filter
        (·.2 != ""))
    else none
  | _, _, _ => none

/-- Values said together: one, `at least 1`, `above 1 to below 10`, `'A' to 'F'` or `[1..10]`. -/
def values (is : List Item) : Option Values :=
  let bound : List Item → Option ((Join.Op × String) × List Item) := fun is => [(["at", "least"], Join.Op.ge), (["above"], .gt), (["at", "most"], .le),
    (["below"], .lt)].findSome? fun (ws, op) => match after ws is with
      | some (v :: rest) => (value v).map fun v => ((op, v), rest)
      | _ => none
  match is with
  | [i] => ((value i).map fun v => [(.eq, v)]).orElse fun _ => match i with
    | .w s => (inBrackets s).filter (!·.isEmpty)
    | _ => none
  | [v, .w "to", w] => do some [(.ge, ← value v), (.le, ← value w)]
  | _ => do
    let (b, rest) ← bound is
    match rest with
    | [] => some [b]
    | .w t :: rest => do
      let (c, rest) ← bound rest
      if (t == "to" || t == "and") && rest.isEmpty then some [b, c] else none
    | _ => none

/-- A list of values, a comma between each two, the last after `or` or `and` or not. -/
def listed (is : List Item) : Option (List Values) :=
  (Counts.atCommas is).mapM fun is =>
    values (match is with
      | .w "or" :: is | .w "and" :: is => is
      | is => is)

/-- What a value constraint limits and to which values, or none where the sentence is no value constraint that lists a
range: `The possible values of Price are at least 1` and `Each Price is at least 1`. -/
def limits (is : List Item) : Option (List Item × List Values) :=
  let split : List String → List Item → Option (List Item × List Values) := fun verbs is =>
    (List.range is.length).findSome? fun k => match is.drop k with
    | .w v :: rest => if verbs.contains v then (listed rest).map (is.take k, ·) else none
    | _ => none
  ((["possible", ""].findSome? fun p => ["values", "value"].findSome? fun v =>
    after (["the", p, v, "of"].filter (· != "")) is).bind (split ["are", "is"])).orElse fun _ =>
  ((after ["each"] is).bind (split ["is"])).filter fun (_, vs) => vs.all fun v => v.all (·.1 != .eq)

/-- A value constraint, or an obligation of one, in NORMA's words, as the sentences that say it: of an object type by its
name (type) at each role it plays, or of the role of a fact type (role). One that lists each value of an object type is
that enumeration. -/
def said (type : List Item → Option Words) (plays : Words → List (BReading × Nat))
    (role : List Item → Option (BReading × Nat)) (is : List Item) : Option (List Verbalization.Obj) := do
  let duty := after ["it", "is", "obligatory", "that"] is
  let (who, vs) ← limits (duty.getD is)
  let os := match type who, vs.mapM (fun | [(.eq, v)] => some v | _ => none) with
    | some n, some ws => if duty.isNone then [.values n ws] else (plays n).flatMap (tests true vs)
    | some n, none => (plays n).flatMap (tests duty.isSome vs)
    | none, _ => (role who).toList.flatMap (tests duty.isSome vs)
  if os.isEmpty then none else some os
end Core.Bounds
