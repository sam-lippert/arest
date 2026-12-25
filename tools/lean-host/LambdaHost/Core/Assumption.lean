import LambdaHost.Core.JoinCore
/-
THE WORLD A FACT TYPE IS READ UNDER. Under the closed world a fact the population lacks is false, and under the open
world it is unknown (Definition 3). A model declares an object type open where its population need not be the whole
truth. A fact type takes the assumption from the object types that play its roles, and one that is derived from the fact
types its rules read, since what is concluded from part of the facts is part of what holds (opened).

A rule that denies a fact concludes from its absence, which is sound where the absence says that the fact is false. So
a schema in which a rule denies an open fact type is refused (infers), and in every other the rules derive over the
store only what they derive over the whole truth, however many rounds they run (sound). Over an open fact type they need
not (unsound). What is known to be false is a fact of its own, which a rule reads as it reads any other.
-/
namespace Core.Assumption
open Finiteness Join

/-- The fact types with a role that one of these object types plays. -/
def openPlayed {α : Type} [BEq α] (O : List α) (players : List (String × List α)) : List String :=
  (players.filter fun p => p.2.any O.contains).map (·.1)

/-- One pass over the rules: the fact types of O, and each that a rule derives from one of them. -/
def openPass (R : List JRule) (O : List String) : List String :=
  R.foldl (fun O r => if O.contains r.head || !(r.legs.any fun l => O.contains l.ft) then O else r.head :: O) O

/-- The open fact types: these and all that are derived from them. A pass that adds one leaves a rule fewer to add. -/
def opened (R : List JRule) (O : List String) : List String := (List.range R.length).foldl (fun O _ => openPass R O) O

/-- Whether each rule that reads an open fact type derives one. -/
def closedUnder (R : List JRule) (O : List String) : Bool :=
  R.all fun r => O.contains r.head || !(r.legs.any fun l => O.contains l.ft)

/-- Whether a rule concludes from the absence of an open fact. -/
def infers (O : List String) (r : JRule) : Bool := r.legs.any fun l => l.neg && O.contains l.ft

/-- W is a truth the store P allows: it holds what P holds, and of a closed fact type nothing else. -/
def Allows (O : List String) (P W : List Fact) : Prop := Sub P W ∧ ∀ f ∈ W, O.contains f.1 = false → f ∈ P

/-- A round of the rules: the facts, and what each rule derives over them. -/
def round (R : List JRule) (P : List Fact) : List Fact := P ++ R.flatMap (derive P)

/-- n rounds of the rules. -/
def rounds (R : List JRule) : Nat → List Fact → List Fact
  | 0, P => P
  | n + 1, P => rounds R n (round R P)

theorem not_infers {O : List String} {r : JRule} (h : infers O r = false) {l : Leg} (hl : l ∈ r.legs)
    (hn : l.neg = true) : O.contains l.ft = false := by
  cases hc : O.contains l.ft with
  | false => rfl
  | true =>
    have : infers O r = true := List.any_eq_true.mpr ⟨l, hl, by rw [hn, hc]; rfl⟩
    rw [h] at this
    cases this

/-- A rule that denies no open fact type derives over the store only what it derives over any truth the store allows. -/
theorem derive_sound {O : List String} {P W : List Fact} {r : JRule} (h : infers O r = false) (hW : Allows O P W) :
    Sub (derive P r) (derive W r) :=
  derive_mono_denied hW.1 fun _ hl hn _ hv => hW.2 _ hv (not_infers h hl hn)

/-- A round keeps the truth one that the store allows, where the rules deny no open fact type and what they derive from
one is open. -/
theorem round_allows {O : List String} {P W : List Fact} {R : List JRule} (h : R.any (infers O) = false)
    (hc : closedUnder R O = true) (hW : Allows O P W) : Allows O (round R P) (round R W) := by
  have hr : ∀ r ∈ R, infers O r = false := fun r hr => by
    cases hi : infers O r with
    | false => rfl
    | true => rw [List.any_eq_true.mpr ⟨r, hr, hi⟩] at h; cases h
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (hW.1 f hf)
    · obtain ⟨r, hm, hd⟩ := List.mem_flatMap.mp hf
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hm, derive_sound (hr r hm) hW f hd⟩)
  · intro f hf ho
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (hW.2 f hf ho)
    · obtain ⟨r, hm, hd⟩ := List.mem_flatMap.mp hf
      have hh : f.1 = r.head := by
        simp only [derive, List.mem_filterMap] at hd
        obtain ⟨e, _, he⟩ := hd
        split at he
        · simp only [Option.map_eq_some_iff] at he
          obtain ⟨_, _, rfl⟩ := he
          rfl
        · cases he
      have hl : ∀ l ∈ r.legs, O.contains l.ft = false := by
        have := List.all_eq_true.mp hc r hm
        rw [← hh, ho, Bool.false_or, Bool.not_eq_true'] at this
        exact fun l hl => by
          cases hc : O.contains l.ft with
          | false => rfl
          | true => rw [List.any_eq_true.mpr ⟨l, hl, hc⟩] at this; cases this
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hm, ?_⟩)
      exact derive_mono_on (fun l h _ v hv => hW.2 _ hv (hl l h)) (fun l _ _ v hv => hW.1 _ hv) f hd

/-- **A denial over the closed world is sound.** Where no rule denies an open fact type, and what is derived from one is
open, all that the rules conclude over the store holds in every truth the store allows. -/
theorem sound {O : List String} {R : List JRule} (h : R.any (infers O) = false) (hc : closedUnder R O = true) :
    ∀ (n : Nat) {P W : List Fact}, Allows O P W → Sub (rounds R n P) (rounds R n W)
  | 0, _, _, hW => hW.1
  | n + 1, _, _, hW => sound h hc n (round_allows h hc hW)

/-- A rule that denies an open fact type can conclude what is false: the store lacks the fact, and a truth it allows
holds it. -/
theorem unsound : ∃ (O : List String) (r : JRule) (P W : List Fact), infers O r = true ∧ Allows O P W ∧
    ∃ f ∈ derive P r, f ∉ derive W r := by
  refine ⟨["holds"], ⟨"free", [.var 0], [⟨"person", [.var 0], false⟩, ⟨"holds", [.var 0], true⟩], []⟩,
    [("person", ["a"])], [("person", ["a"]), ("holds", ["a"])], by decide, ⟨?_, ?_⟩, ("free", ["a"]), by decide, by decide⟩
  · intro f hf
    rcases List.mem_singleton.mp hf with rfl
    simp
  · intro f hf ho
    rcases List.mem_cons.mp hf with rfl | hf
    · simp
    · rcases List.mem_singleton.mp hf with rfl
      exact absurd ho (by decide)

end Core.Assumption
