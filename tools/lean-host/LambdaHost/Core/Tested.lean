import LambdaHost.Core.Counts
import LambdaHost.Core.Readings
/-!
A CONSTRAINT THAT APPLIES A FUNCTION. `It is impossible that some Parcel bears some Label and that Label is dashed` says
a fact and a test of a value, and a test is a function, which has no facts for a join to read. A rule calculates with
functions (Fn.lean), so such a constraint is read as what it says: a derived fact type holds the objects of which its
clauses hold at once, `Parcel with Label is found where parcel bears label and label is dashed at once`, and that
nothing is found there (found, never). A conditional says that its clauses and the contrary of its conclusion never hold
at once (contraries); where a function calculates a value of the conclusion, the contrary is that the value calculated is
another (unlike). The derived fact type has a fact for each row of its clauses' join that passes every test, so nothing
is found exactly where no row does (none_found).
-/
namespace Core.Tested
open Verbalization (Words BReading Atom Term)

/-- A clause, denied or said. -/
abbrev Clause := Bool × Atom

/-- What the sentences say of a reading and of a clause: the facts there can be, and the function that a clause
applies, with the role it answers. -/
structure Known where
  sp : List (Words × Words)
  res : BReading → Option (String × Option (List Nat × List Nat))
  applied : Clause → Option (Option Nat)
  derived : BReading → Bool

/-- Whether a clause says a fact or what its object is, and neither compares two values nor applies a function. -/
def Known.reads (k : Known) (a : Atom) : Bool :=
  (k.applied (false, a)).isNone && (Join.cmpAtomIn k.sp k.res a).isNone

/-- The number that an object is given which no clause says. -/
def fresh (cs : List Clause) : Nat := (cs.flatMap fun c => c.2.ts.filterMap (·.sub)).foldl max 0 + 1

/-- The contrary of a clause, as the clauses that say it: it is denied, or where a function calculates its value, the
value calculated is another. -/
def unlike (k : Known) (n : Nat) (c : Atom) : List Clause :=
  match k.applied (false, c) with
  | some (some i) =>
    let noun := Join.nounAt c.r i
    let it := c.ts.getD i {}
    [(false, ⟨c.r, c.ts.set i { q := .some, sub := some n }⟩),
      (false, ⟨⟨noun, [(["is", "not", "equal", "to"], [], noun)], []⟩, [{ q := .that, sub := some n },
        { it with q := if it.val.isSome then it.q else .that }]⟩)]
  | _ => [(true, c)]

/-- The sets of clauses that a constraint says never hold at once, each with whether it is an obligation. A conditional
whose conclusion names an object that its conditions do not says more than that, and so does one that derives. -/
def contraries (k : Known) : Verbalization.Obj → Option (Bool × List (List Clause))
  | .impossible d as => some (d, [as.map (false, ·)])
  | .deontic .obligatory (.drule false c as) => (conditional [c] as).map (true, ·)
  | .deontic .obligatory (.jrule false cs as) => (conditional cs as).map (true, ·)
  | .drule false c as => (conditional [c] as).map (false, ·)
  | .jrule false cs as => (conditional cs as).map (false, ·)
  | _ => none
where
  conditional (cs : List Atom) (as : List Clause) : Option (List (List Clause)) :=
    let al := Join.linksIn k.sp (cs ++ as.map (·.2))
    let had := Join.keysOf al (as.map (·.2))
    if cs.all fun c => !k.derived c.r && (Join.keysOf al [c]).all had.contains then
      some (cs.map fun c => as ++ unlike k (fresh (as ++ cs.map (false, ·))) c)
    else none

/-- The objects that clauses are about: those that a fact they say has, each once. -/
def about (k : Known) (cs : List Clause) : List (Words × Option Nat) :=
  let al := Join.linksIn k.sp (cs.map (·.2))
  (Join.keysOf al ((cs.filter fun c => !c.1 && k.reads c.2).map (·.2))).filter fun v => v.1.head? != some ""

/-- A number as a word. -/
def nth (n : Nat) : String :=
  ["first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth"].getD (n - 1) ("number" ++ toString n)

/-- A value within a predicate: its letters and digits, and any other character by its number. -/
def spelled (v : String) : String :=
  "".intercalate (v.toList.map fun c => if c.isAlphanum then String.singleton c else "x" ++ toString c.toNat)

/-- What a clause says, as words within a predicate. -/
def Clause.words (c : Clause) : Words :=
  let role := fun (i : Nat) =>
    let t := c.2.ts.getD i {}
    Counts.within (Join.nounAt c.2.r i) ++ (t.sub.toList.map nth) ++ (t.val.toList.map spelled) ++
      (if t.q = .no then ["none"] else [])
  (if c.1 then ["not"] else []) ++ role 0 ++
    ((c.2.r.mids.zipIdx 1).flatMap fun (m, i) => Counts.within (m.1 ++ m.2.1) ++ role i) ++ Counts.within c.2.r.tail

/-- The reading of what is found where clauses hold at once. -/
def reading (v : Words × Option Nat) (vs : List (Words × Option Nat)) (cs : List Clause) : BReading :=
  ⟨v.1, vs.map fun v => (["with"], [], v.1),
    ["is", "found", "where"] ++ ["and"].intercalate (cs.map Clause.words) ++ ["at", "once"]⟩

/-- A clause of the rule, whose consequent has named the objects the clauses are about: each it names is that one. -/
def Clause.back (vs : List (Words × Option Nat)) (c : Clause) : Clause :=
  (c.1, ⟨c.2.r, c.2.ts.zipIdx.map fun (t, i) =>
    if t.q = .some && t.val.isNone && vs.contains (Join.nounAt c.2.r i, t.sub) then { t with q := .that } else t⟩)

/-- The fact type of the objects that clauses hold of at once, and the rule that derives it. -/
def found (v : Words × Option Nat) (vs : List (Words × Option Nat)) (cs : List Clause) : List Verbalization.Obj :=
  let r := reading v vs cs
  [.factType r true, .drule true ⟨r, (v :: vs).map fun v => { sub := v.2 }⟩ (cs.map (Clause.back (v :: vs)))]

/-- Whether a sentence declares a fact type. -/
def declares : Verbalization.Obj → Bool
  | .factType _ _ => true
  | _ => false

/-- That nothing is found there. -/
def never (duty : Bool) (v : Words × Option Nat) (vs : List (Words × Option Nat)) (cs : List Clause) : Verbalization.Obj :=
  .impossible duty [⟨reading v vs cs, (List.range (vs.length + 1)).map fun i => { q := .some, sub := some (i + 1) }⟩]

/-- Whether a clause of a sentence applies a function. -/
def applies (k : Known) (o : Verbalization.Obj) : Bool := (sentenceAtoms o).any fun a => (k.applied (false, a)).isSome

/-- A sentence as it is tested, and what it is tested over: a constraint that applies a function as that nothing is found
where its clauses hold at once, and any other as it is said. -/
def restated (k : Known) (o : Verbalization.Obj) : List Verbalization.Obj × List Verbalization.Obj :=
  if !applies k o then ([o], []) else
  match contraries k o with
  | none => ([o], [])
  | some (duty, css) =>
    match css.mapM fun cs => match about k cs with
      | v :: vs => some (never duty v vs cs, found v vs cs)
      | [] => none with
    | some ps => (ps.map (·.1), ps.flatMap (·.2))
    | none => ([o], [])

/-! ### What is found -/

/-- A sentence that applies no function is as it is said, and adds nothing. -/
theorem restated_other {k : Known} {o : Verbalization.Obj} (h : applies k o = false) : restated k o = ([o], []) := by
  simp [restated, h]

/-- The join that tests that nothing is found in the fact type d of n roles. -/
def neverRule (name d : String) (n : Nat) : Join.JRule :=
  { head := name, out := (List.range n).map .var, legs := [{ ft := d, args := (List.range n).map .var, neg := false }] }

/-- **Nothing is found exactly where no row passes.** Where the facts of d are those that the calculated rule a derives
over P₀, the test over d finds nothing exactly where each row of a's join leaves its function without an answer: some
test of the row fails. -/
theorem none_found {P P₀ : List Fact} {a : Agg.ARule} {name : String} {n : Nat} (hs : a.op.single = true)
    (hd : ∀ v, (a.head, v) ∈ P ↔ (a.head, v) ∈ a.derive P₀) (hn : ∀ v, (a.head, v) ∈ P → v.length = n) :
    Join.derive P (neverRule name a.head n) = [] ↔ ∀ r ∈ a.rows P₀, a.rowFact? r = none := by
  have found : Join.derive P (neverRule name a.head n) = [] ↔ ∀ v, (a.head, v) ∉ P := by
    have one := fun f => Counts.mem_one (P := P) (q := neverRule name a.head n) (k := a.head) (n := n) rfl
      (by simp [neverRule, Join.vars, List.filterMap_map, Function.comp_def]) (by simp [neverRule]) f
    rw [List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h v hv
      exact h _ ((one _).mpr ⟨v, hn v hv, hv, by simp [neverRule], rfl⟩)
    · intro h f hf
      obtain ⟨v, -, hv, -⟩ := (one f).mp hf
      exact h v hv
  have named : ∀ r f, a.rowFact? r = some f → f.1 = a.head := by
    intro r f h
    unfold Agg.ARule.rowFact? at h
    split at h <;> simp_all
    all_goals (rw [← h])
  rw [found]
  constructor
  · intro h r hr
    cases e : a.rowFact? r with
    | none => rfl
    | some f =>
      have hf : f ∈ a.derive P₀ := by
        rw [Agg.ARule.derive, hs, ite_eq_left rfl]
        exact List.mem_filterMap.mpr ⟨r, hr, e⟩
      have hh := named r f e
      obtain ⟨k, v⟩ := f
      cases hh
      exact absurd ((hd v).mpr hf) (h v)
  · intro h v hv
    have hv := (hd v).mp hv
    rw [Agg.ARule.derive, hs, ite_eq_left rfl] at hv
    obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hv
    rw [h r hr] at e
    cases e
end Core.Tested
