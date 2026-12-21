import LambdaHost.Verbalization

/-!
An elementary FORML fact has a predicate reading and an ordered value
for each role. The first noun is a role too. Check the number of values
before printing, since zipping an unchecked list could lose a value.
Repeated players, repeated values and repeated facts are ordinary cases.

A zero-place assertion has no role player. Reify its identity explicitly
as "Proposition 'p' holds" in a vocabulary reserving that reading. The
proposition name identifies the assertion and is not an argument of p.
-/
namespace Core.AtomReadings
open Verbalization (BReading Segmenter Tok parse verbalize wf)

abbrev Row := BReading × List String
abbrev Sentence := List Tok

def object (r : Row) : Verbalization.Obj := .fact r.1 r.2

def row? : Verbalization.Obj → Option Row
  | .fact r vs => some (r, vs)
  | _ => none

def read (S : Segmenter) (ts : Sentence) : Option Row := (parse S ts).bind row?

def readAll (S : Segmenter) (lines : List Sentence) := lines.mapM (read S)

def say (S : Segmenter) (rows : List Row) : Option (List Sentence) :=
  if rows.all (fun r => wf S (object r)) then some (rows.map fun r => verbalize (object r)) else none

theorem read_iff (S : Segmenter) (ts : Sentence) (r : Row) :
    read S ts = some r ↔ parse S ts = some (object r) := by
  cases r
  cases hp : parse S ts with
  | none => simp [read, hp]
  | some o => cases o <;> simp [read, hp, row?, object]

/-- This uses the ordinary grammar and token printer on the whole input.
No filter discards a sentence that failed to parse. -/
theorem recover (S : Segmenter) (rows : List Row) (h : ∀ r ∈ rows, wf S (object r) = true) :
    readAll S (rows.map fun r => verbalize (object r)) = some rows := by
  unfold readAll
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.forall_mem_cons.mp h
    have first := (read_iff S _ r).mpr (Verbalization.parse_verbalize S _ hr)
    rw [List.map_cons, List.mapM_cons, first, ih hrs]
    rfl

theorem parsed (S : Segmenter) (lines : List Sentence) (rows : List Row)
    (h : readAll S lines = some rows) : ∀ r ∈ rows, wf S (object r) = true := by
  unfold readAll at h
  induction lines generalizing rows with
  | nil => simp at h; simp [h]
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r, hr, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hrs, he⟩ := Option.bind_eq_some_iff.mp rest
    have e : r :: rs = rows := Option.some.inj he
    rw [← e]
    exact List.forall_mem_cons.mpr
      ⟨Verbalization.wf_of_parse S ((read_iff S t r).mp hr), ih rs hrs⟩

theorem canonical (S : Segmenter) : Verbalization.RoundTrip (readAll S) id
    (fun rows => rows.map fun r => verbalize (object r)) := by
  intro lines rows h
  simpa using recover S rows (parsed S lines rows h)

theorem checked (S : Segmenter) (rows : List Row) :
    (say S rows).bind (readAll S) = some rows ↔ ∀ r ∈ rows, wf S (object r) = true := by
  unfold say
  split
  · rename_i h
    rw [List.all_eq_true] at h
    exact ⟨fun _ => h, fun _ => recover S rows h⟩
  · rename_i h
    rw [List.all_eq_true] at h
    exact iff_of_false (by simp) h

theorem rejects (S : Segmenter) (rows : List Row) (r : Row) (hr : r ∈ rows)
    (bad : r.2.length ≠ r.1.mids.length + 1) : say S rows = none := by
  have h : ¬∀ x ∈ rows, wf S (object x) = true := by
    intro all
    have f := all r hr
    simp [object, wf, bad] at f
  exact ite_eq_right (mt List.all_eq_true.mp h)

/-- The literal at every position is recovered without a lookup by noun
or value. A repeated noun can bind distinct values or the same value. -/
theorem ordered (S : Segmenter) (r : Row) (h : wf S (object r) = true) (i : Nat) :
    (Verbalization.litsOf (verbalize (object r)))[i]? = r.2[i]? := by
  have hl : r.2.length = r.1.mids.length + 1 := by
    simp only [object, wf, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  rw [object, verbalize, Verbalization.litsOf_factToks r.1 r.2 hl]

/-- For atoms in rules, the argument at a position is a full term.
Recover the quantifier, subscript and optional value for every role. -/
theorem terms (S : Segmenter) (a : Verbalization.Atom) (h : Verbalization.atomOK S a = true) :
    Verbalization.parseAtom S (Verbalization.atomToks a) = some a ∧
    ∀ i : Nat, (Verbalization.parseAtom S (Verbalization.atomToks a)).bind
      (fun b => b.ts[i]?) = a.ts[i]? := by
  rw [Verbalization.parseAtom_atomToks S a h]
  exact ⟨rfl, fun _ => rfl⟩

def holds : BReading := ⟨["Proposition"], [], ["holds"]⟩
def proposition (name : String) : Row := (holds, [name])

/-- Distinguish a nullary assertion from an ordinary instance even when
both have the same name. Only the reserved reading denotes an assertion. -/
def unquoteRow : Row → Option (String ⊕ Row)
  | (r, vs) => if r = holds then
      match vs with
      | [name] => some (.inl name)
      | _ => none
    else some (.inr (r, vs))

def quoteRow : String ⊕ Row → Row := Sum.elim proposition id

def admitted (S : Segmenter) : String ⊕ Row → Prop
  | .inl _ => Verbalization.wfB S holds = true
  | .inr r => r.1 ≠ holds ∧ wf S (object r) = true

theorem arbitrary (S : Segmenter) (a : String ⊕ Row) (h : admitted S a) :
    (read S (verbalize (object (quoteRow a)))).bind unquoteRow = some a := by
  have hw : wf S (object (quoteRow a)) = true := by
    cases a with
    | inl name => simpa [quoteRow, proposition, object, wf, holds, admitted] using h
    | inr r => exact h.2
  rw [(read_iff S _ _).mpr (Verbalization.parse_verbalize S _ hw), Option.bind_some]
  cases a with
  | inl name => simp [quoteRow, proposition, unquoteRow]
  | inr r => simp [quoteRow, unquoteRow, h.1]

structure Correct : Prop where
  roundTrip : ∀ S, Verbalization.RoundTrip (readAll S) id
    (fun rows => rows.map fun r => verbalize (object r))
  exactRows : ∀ S rows, (∀ r ∈ rows, wf S (object r) = true) →
    readAll S (rows.map fun r => verbalize (object r)) = some rows
  complete : ∀ S rows, (say S rows).bind (readAll S) = some rows ↔ ∀ r ∈ rows, wf S (object r) = true
  arity : ∀ S rows (r : Row), r ∈ rows → r.2.length ≠ r.1.mids.length + 1 → say S rows = none
  positions : ∀ S r, wf S (object r) = true → ∀ i : Nat,
    (Verbalization.litsOf (verbalize (object r)))[i]? = r.2[i]?
  bound : ∀ S a, Verbalization.atomOK S a = true →
    Verbalization.parseAtom S (Verbalization.atomToks a) = some a ∧
    ∀ i : Nat, (Verbalization.parseAtom S (Verbalization.atomToks a)).bind
      (fun b => b.ts[i]?) = a.ts[i]?
  reification : ∀ S a, admitted S a →
    (read S (verbalize (object (quoteRow a)))).bind unquoteRow = some a

theorem correct : Correct := ⟨canonical, recover, checked, rejects, ordered, terms, arbitrary⟩

private def vocabulary := Verbalization.vocabulary [["Proposition"], ["Term"]]
private def substitution : BReading :=
  ⟨["Term"], [(["replaces"], [], ["Term"]), (["in"], [], ["Term"]), (["yielding"], [], ["Term"])], []⟩
private def repeated : Row := (substitution, ["x", "y", "x", "z"])

example (name : String) :
    verbalize (object (proposition name)) = [.word "Proposition", .lit name, .word "holds"] := rfl
example (name : String) :
    (read vocabulary (verbalize (object (proposition name)))).bind unquoteRow = some (.inl name) :=
  arbitrary vocabulary (.inl name) (by change Verbalization.wfB vocabulary holds = true; decide)
example : (say vocabulary [repeated, repeated]).bind (readAll vocabulary) = some [repeated, repeated] :=
  (checked _ _).mpr (by simp; decide)
#guard say vocabulary [repeated, (substitution, ["x", "y", "z"])] == none
#guard say vocabulary [(substitution, ["x", "y", "x", "z", "z"])] == none
#guard say vocabulary [(holds, [])] == none

end Core.AtomReadings
