import LambdaHost.Core.Conjoined
/-!
A VALUE THAT A CLAUSE NAMES. `Patient has Gender iff that Patient is some MalePatient and Gender = 'M'` concludes of each
male patient the gender M. No clause of the rule says a fact that holds the gender; the last one names it. So the rule
says what `Patient has Gender 'M' iff that Patient is some MalePatient` does, and is read so: the value stands wherever
the rule says that object, and the clause that named it is gone (named). What the rule concludes stays what it was
(concludes_named). Where a clause says a fact of the object, its values come from there, and the comparison is a
comparison.
-/
namespace Core.Named
open Verbalization (Words Atom Term)

/-- What a rule's term stands for: its noun, and its number where the rule numbers it. -/
abbrev Key := Words × Option Nat

/-- The object of a term of a clause, where the term has no value of its own. -/
def keyAt (a : Atom) (tj : Term × Nat) : Option Key :=
  if tj.1.val.isNone then some (Join.nounAt a.r tj.2, tj.1.sub) else none

/-- Whether a clause says an object. -/
def says (k : Key) (a : Atom) : Bool := a.ts.zipIdx.any fun tj => keyAt a tj == some k

/-- A clause with a value for an object it says. -/
def give (k : Key) (x : String) (a : Atom) : Atom :=
  { a with ts := a.ts.zipIdx.map fun tj => if keyAt a tj == some k then { tj.1 with val := some x } else tj.1 }

/-- The object and the value of a clause that names one: `Gender = 'M'`. -/
def value? (p : Bool × Atom) : Option (Key × String) :=
  match p with
  | (false, ⟨⟨n, [(v, [], m)], []⟩, [t, u]⟩) =>
    if n == m && Join.cmpVerb v == some .eq && t.val.isNone then u.val.map fun x => ((n, t.sub), x) else none
  | _ => none

/-- A rule's conclusions and clauses with the values that its clauses name: of an object that a conclusion says, and no
clause says a fact of (`held`). -/
def named (held : Key → List (Bool × Atom) → Bool) (cs : List Atom) (as : List (Bool × Atom)) :
    Option (List Atom × List (Bool × Atom)) :=
  as.findSome? fun p => (value? p).bind fun (k, x) =>
    let rest := as.filter (· != p)
    if cs.any (says k) && !rest.isEmpty && !held k as then
      some (cs.map (give k x), rest.map fun q => (q.1, give k x q.2))
    else none

/-- The same for each value named. -/
def all (held : Key → List (Bool × Atom) → Bool) : Nat → List Atom → List (Bool × Atom) → List Atom × List (Bool × Atom)
  | 0, cs, as => (cs, as)
  | n + 1, cs, as => match named held cs as with
    | some (cs', as') => all held n cs' as'
    | none => (cs, as)

/-- A rule with the values that its clauses name. -/
def read (held : Key → List (Bool × Atom) → Bool) : Denied.Said → Denied.Said
  | .drule i c as => match all held as.length [c] as with
    | ([c'], as') => .drule i c' as'
    | _ => .drule i c as
  | .jrule i cs as => let r := all held as.length cs as; .jrule i r.1 r.2
  | .deontic d o => .deontic d (read held o)
  | o => o

theorem says_give (k : Key) (x : String) (a : Atom) : says k (give k x a) = false := by
  simp only [says, give, List.any_eq_false]
  intro tj h
  obtain ⟨t, j⟩ := tj
  replace h := List.mem_zipIdx_iff_getElem?.mp h
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨u, i⟩, hu, rfl⟩ := h
  have hi : j = i := by
    rw [List.getElem?_zipIdx] at hu
    obtain ⟨_, _, hu⟩ := Option.map_eq_some_iff.mp hu
    simpa using (congrArg Prod.snd hu)
  subst hi
  by_cases e : keyAt a (u, j) = some k
  · rw [ite_eq_left (by simpa using e)]
    simp [keyAt]
  · rw [ite_eq_right (by simpa using e)]
    simpa [keyAt] using e

section
variable {β : Type} {Q : (Key → String) → Atom → Prop} {C : (Key → String) → Atom → β}
  -- a clause under an assignment of values to objects: a value it says for an object is the object's, where the
  -- assignment has it so, and an object it does not say does not matter to it
  (given : ∀ σ k a, Q σ (give k (σ k) a) ↔ Q σ a)
  (other : ∀ σ k x a, says k a = false → (Q (fun j => if j = k then x else σ j) a ↔ Q σ a))
  (givenC : ∀ σ k a, C σ (give k (σ k) a) = C σ a)
  (otherC : ∀ σ k x a, says k a = false → C (fun j => if j = k then x else σ j) a = C σ a)
  -- and a clause that names a value holds where the object has it
  (names : ∀ σ p k x, value? p = some (k, x) → (Denied.Holds (Q σ) p ↔ σ k = x))
include given other givenC otherC names

/-- What a rule concludes: of each assignment under which its clauses hold, its conclusions. -/
def Concludes (Q : (Key → String) → Atom → Prop) (C : (Key → String) → Atom → β) (cs : List Atom)
    (as : List (Bool × Atom)) (f : List β) : Prop :=
  ∃ σ, (∀ p ∈ as, Denied.Holds (Q σ) p) ∧ cs.map (C σ) = f

theorem concludes_one {held : Key → List (Bool × Atom) → Bool} {cs cs' : List Atom} {as as' : List (Bool × Atom)}
    (h : named held cs as = some (cs', as')) (f : List β) : Concludes Q C cs' as' f ↔ Concludes Q C cs as f := by
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨k, x⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  cases h
  have moved : ∀ σ, σ k = x → ∀ q : Bool × Atom, Denied.Holds (Q σ) (q.1, give k x q.2) ↔ Denied.Holds (Q σ) q := by
    intro σ hk q
    obtain ⟨n, a⟩ := q
    have := given σ k a
    rw [hk] at this
    cases n <;> simp [Denied.Holds, this]
  constructor
  · rintro ⟨σ, ha, hc⟩
    let τ : Key → String := fun j => if j = k then x else σ j
    have hk : τ k = x := by simp [τ]
    refine ⟨τ, fun q hq => ?_, ?_⟩
    · by_cases e : q = p
      · subst e; exact (names τ q k x hv).mpr hk
      · refine (moved τ hk q).mp ?_
        have := ha (q.1, give k x q.2) (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using e⟩, rfl⟩)
        have same := other σ k x (give k x q.2) (says_give k x q.2)
        obtain ⟨n, a⟩ := q
        cases n <;> simpa [Denied.Holds, τ, same] using this
    · rw [← hc, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      have h1 := givenC τ k c
      rw [hk] at h1
      rw [Function.comp_apply, ← h1]
      exact otherC σ k x _ (says_give k x c)
  · rintro ⟨σ, ha, hc⟩
    have hk : σ k = x := (names σ p k x hv).mp (ha p hp)
    refine ⟨σ, fun q hq => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (moved σ hk r).mpr (ha r (List.mem_filter.mp hr).1)
    · rw [← hc, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      have h1 := givenC σ k c
      rw [hk] at h1
      exact h1

/-- A rule with the values that its clauses name concludes what the rule concludes. -/
theorem concludes_named {held : Key → List (Bool × Atom) → Bool} : ∀ (n : Nat) (cs : List Atom) (as : List (Bool × Atom))
    (f : List β), Concludes Q C (all held n cs as).1 (all held n cs as).2 f ↔ Concludes Q C cs as f
  | 0, _, _, _ => Iff.rfl
  | n + 1, cs, as, f => by
    unfold all
    split
    · rename_i cs' as' h
      exact (concludes_named n cs' as' f).trans (concludes_one given other givenC otherC names h f)
    · exact Iff.rfl
end

end Core.Named
