import LambdaHost.Core.ChangeMeets
import LambdaHost.Core.ReachReads

/-! # A state of a change, read from the store -/
namespace Core.Change
open Mu Algebra JoinForm Reach

/-- What a store answers by its driver, of a fact type by some values at a role and as a whole: the facts that it holds, each of as
many values as its fact type has roles. -/
structure Stored (J : Calc) (Pl : String × Option Nat → Prop) (db : Obj) (w : String → Option Nat) (O : Fact → Prop)
    (role : String → Nat → List String → List (List String)) (all : String → List (List String)) : Prop where
  at_ : ∀ {k : String} {j : Nat}, Pl (k, some (j + 1)) → ∀ xs : List String,
    J.R (.prim "file:at") (.q [db, .a k, .n (j + 1), .q (xs.map .a)]) (.q ((role k j xs).map row))
  ofAll : ∀ k, Pl (k, none) → J.R (.prim "file:read") (.q [db, .a k]) (.q ((all k).map row))
  heldAt : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs
  held : ∀ k vs, vs ∈ all k ↔ O (k, vs)
  wide : ∀ k vs, O (k, vs) → w k = some vs.length

section
variable {J : Calc} (hJ : Steady J) {Pl : String × Option Nat → Prop} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)}

/-- What a store answers of a fact type: the facts with one of some values at a role, or all of them. -/
def storedOf (role : String → Nat → List String → List (List String)) (all : String → List (List String)) (k : String) (xs : List String) :
    Option Nat → List Fact
  | some j => if xs.isEmpty then [] else (role k j xs).map (k, ·)
  | none => (all k).map (k, ·)

/-- What a leg reads in a state: of a fact type given with the schema, its facts; of another one, what the store holds of it
and the state has not lost, and what the state gained. -/
def readIn (lit : String → Bool) (C : List Fact) (role : String → Nat → List String → List (List String)) (all : String → List (List String))
    (S : St) (k : String) (j : Option Nat) (xs : List String) : List Fact :=
  if lit k then C.filter (·.1 == k) else heldOf S.1 S.2 k (storedOf role all k xs j)

/-- The facts of a state, as a list: those of the store that it has not lost, those it gained, and those given with the
schema. -/
def factsIn (lit : String → Bool) (C F : List Fact) (S : St) : List Fact :=
  ((F.filter fun f => !decide (f ∈ S.1)) ++ S.2).filter (fun f => !lit f.1) ++ C

theorem lists_in {lit : String → Bool} {C F : List Fact} (hC : ∀ c ∈ C, lit c.1 = true) (hF : ∀ f, f ∈ F ↔ O f) (S : St) :
    Lists lit C (factsIn lit C F S) (S.holds O) where
  held x h := by
    simp only [factsIn, List.mem_append, List.mem_filter, h, Bool.not_false, and_true, Bool.not_eq_true', decide_eq_false_iff_not, hF, St.holds]
    have no : x ∉ C := fun c => by rw [hC x c] at h; cases h
    simp only [no, or_false]
  const x h := by
    simp only [factsIn, List.mem_append, List.mem_filter, h, Bool.not_true, Bool.false_eq_true, and_false, false_or]

include hJ

/-- Rows to the facts of their type. -/
theorem tagged_run {k : String} {rows : List (List String)} {g : Form} {x : Obj} (h : J.R g x (.q [.a k, .q (rows.map row)])) :
    J.R (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") g)) x (popObj (rows.map (k, ·))) := by
  refine .comp hJ (.comp hJ h (.pure hJ rfl (by rw [evF_prim, prim_distl]))) (.pure hJ rfl ?_)
  rw [List.map_map, popObj, List.map_map]
  exact each_ev fun vs _ => rfl

/-- A fact type's facts for the values of a leg, as the program asks the store for them. -/
private theorem stored_run (a : Stored J Pl db w O role all) (ask : J.Std "change:ask" askF) {lost gained : List Fact} {k : String}
    (xs : List String) : ∀ {j : Option Nat}, (match j.map (· + 1) with
      | some j => Pl (k, some j)
      | none => Pl (k, none)) → J.R (match j with
        | some j => Form.comp (.prim "change:ask")
            (Core.listF [.sel 1, .comp (.sel 1) (.sel 2), .const (.a k), .const (.n (j + 1))])
        | none => .comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.const (.a k))
            (.comp (.prim "file:read") (.pair (.comp (.sel 1) (.sel 2)) (.const (.a k)))))))
        (.q [.q (xs.map .a), stateO db lost gained]) (popObj (storedOf role all k xs j))
  | none, pl => by
    exact tagged_run hJ (.pair hJ (.const hJ) (.comp hJ (.pair hJ (.pure hJ (f := .comp (.sel 1) (.sel 2)) rfl rfl) (.const hJ)) (a.ofAll k pl)))
  | some j, pl => by
    refine .comp hJ (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ (f := .comp (.sel 1) (.sel 2)) rfl rfl) (.cons hJ (.const hJ) (.cons hJ (.const hJ) (.nil hJ))))) ?_
    refine Calc.R.named hJ rfl ask ?_
    refine .when hJ (b := xs.isEmpty) rfl (by cases xs <;> rfl) (fun he => ?_) fun he => ?_
    · simp only [storedOf, he, ↓reduceIte]; exact .const hJ
    · simp only [storedOf, he, Bool.false_eq_true, ↓reduceIte]
      exact tagged_run hJ (.pair hJ (.pure hJ rfl rfl) (.comp hJ (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
        (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.nil hJ))))) (a.at_ pl xs)))

omit hJ in
/-- What is read of a state is what it holds, whatever its size. -/
theorem reads_in (a : Stored J Pl db w O role all) {lit : String → Bool} {C F : List Fact} (hC : ∀ c ∈ C, lit c.1 = true)
    (hF : ∀ f, f ∈ F ↔ O f) (S : St) : Reader J [] (stateO db S.1 S.2) (factsIn lit C F S) (readIn lit C role all S) where
  run k j xs h := by cases h
  sub k j xs f h := by
    unfold readIn at h
    split at h
    · rename_i l
      obtain ⟨h, e⟩ := List.mem_filter.mp h
      exact ⟨List.mem_append_right _ h, by simpa using e⟩
    · rename_i nl
      have nl : lit k = false := by simpa using nl
      have stored : ∀ f ∈ storedOf role all k xs j, O f ∧ f.1 = k := by
        intro f hf
        cases j with
        | none => obtain ⟨vs, h, rfl⟩ := List.mem_map.mp hf; exact ⟨(a.held _ _).mp h, rfl⟩
        | some j =>
          by_cases he : xs.isEmpty = true
          · simp only [storedOf, he, ↓reduceIte, List.not_mem_nil] at hf
          · simp only [storedOf, he, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hf
            obtain ⟨vs, h, rfl⟩ := hf
            exact ⟨((a.heldAt _ _ _ _).mp h).1, rfl⟩
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h, n⟩ := List.mem_filter.mp h
        obtain ⟨o, rfl⟩ := stored f h
        refine ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨(hF f).mpr o, ?_⟩), by simp [nl]⟩), rfl⟩
        simpa using n
      · obtain ⟨h, e⟩ := List.mem_filter.mp h
        have e : f.1 = k := by simpa using e
        exact ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append_right _ h, by simp [e, nl]⟩), e⟩
  at' k j xs f h e v := by
    subst e
    unfold readIn
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h, nl⟩ := List.mem_filter.mp h
      have nl : lit f.1 = false := by simpa using nl
      rw [nl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h, n⟩ := List.mem_filter.mp h
        refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by simpa using n⟩)
        have ne : xs.isEmpty = false := by cases xs <;> simp_all
        simp only [storedOf, ne, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨f.2, (a.heldAt _ _ _ _).mpr ⟨(hF f).mp h, v⟩, rfl⟩
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp⟩)
    · rw [hC f h]; exact List.mem_filter.mpr ⟨h, by simp⟩
  all k xs f h e := by
    subst e
    unfold readIn
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h, nl⟩ := List.mem_filter.mp h
      have nl : lit f.1 = false := by simpa using nl
      rw [nl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_append.mp h with h | h
      · obtain ⟨h, n⟩ := List.mem_filter.mp h
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f.2, (a.held _ _).mpr ((hF f).mp h), rfl⟩, by simpa using n⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp⟩)
    · rw [hC f h]; exact List.mem_filter.mpr ⟨h, by simp⟩

theorem reader_in (a : Stored J Pl db w O role all) (ask : J.Std "change:ask" askF) (held : J.Std "change:held" heldF)
    {lit : String → Bool} {C F : List Fact} (hC : ∀ c ∈ C, lit c.1 = true) (hF : ∀ f, f ∈ F ↔ O f) {asks : List (String × Option Nat)}
    (placed : ∀ k j, (k, j) ∈ asks → lit k = false ∧ match j with
      | some j => Pl (k, some j)
      | none => Pl (k, none))
    {S : St} (fewL : S.1.length < 2 ^ 61) (fewG : S.2.length < 2 ^ 61) :
    Reader J asks (stateO db S.1 S.2) (factsIn lit C F S) (readIn lit C role all S) where
  run k j xs h := by
    obtain ⟨nl, pl⟩ := placed _ _ h
    rw [readIn, nl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have stored := stored_run hJ a ask (lost := S.1) (gained := S.2) xs pl
    refine .comp hJ (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.const hJ) (.cons hJ stored (.nil hJ)))) ?_
    exact Calc.R.named hJ rfl held (heldF_run hJ fewL fewG k)
  sub := (reads_in a hC hF S).sub
  at' := (reads_in a hC hF S).at'
  all := (reads_in a hC hF S).all

end
end Core.Change
