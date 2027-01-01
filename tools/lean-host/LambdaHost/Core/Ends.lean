import LambdaHost.Core.TextPieces
import LambdaHost.Core.SubmitAnswers
/-
WHETHER A TEXT STARTS OR ENDS WITH ANOTHER, as lambda/base says it: text:heads compares the front of a sequence with another
sequence, text:starts asks it of two texts' characters, and text:ends of their characters from the last to the first.
-/
namespace Core
namespace Theta
open Mu Algebra

/-- The definitions that compare a text's start and its end, over lambda/base. -/
structure EndDefs (defs : Defs) : Prop extends DedupDefs defs where
  onBase : OnBase defs
  reverse : defs["reverse"]? = none
  heads : defs["text:heads"]? = some L.«text:heads»
  starts : defs["text:starts"]? = some L.«text:starts»
  ends : defs["text:ends"]? = some L.«text:ends»

section ends
variable {defs : Defs} {reg : Reg} (hd : EndDefs defs)

theorem one_inj {a b : List Char} : run a = run b ↔ a = b := by
  constructor
  · intro h
    have h' : a.map one = b.map one := by simpa [run] using h
    refine List.map_inj_right (fun x y h => ?_) |>.mp h'
    have : String.singleton x = String.singleton y := by simpa [one] using h
    simpa using congrArg String.toList this
  · rintro rfl; rfl

include hd

/-- Whether a run of characters starts with another. -/
theorem Den_heads (a b : List Char) (ha : a.length < 2 ^ 63 - 1) :
    Den defs reg (.s "text:heads") (.q #[run a, run b]) = some (Mu.tv (b.isPrefixOf a)) := by
  have e1 : Den defs reg (.n 1) (.q #[run a, run b]) = some (run a) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[run a, run b]) = some (run b) := eN2 _ _ _
  have l1 : Den defs reg (.s "length") (run a) = some (.n a.length) := by
    simpa [run] using Den_length_v (reg := reg) hd.toDedupDefs (a.map one)
  have l2 : Den defs reg (.s "length") (run b) = some (.n b.length) := by
    simpa [run] using Den_length_v (reg := reg) hd.toDedupDefs (b.map one)
  have take : Den defs reg (.s "theta:take") (.q #[run a, .n b.length]) = some (run (a.take b.length)) := by
    have := Den_take (reg := reg) hd.onBase (a.map one) b.length (by simpa using ha)
    simpa [run, List.map_take] using this
  rw [Den_def defs reg hd.heads, L.«text:heads»]
  simp only [eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, e1, e2, l1, l2, take,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_lt_n hd.toDedupDefs, Den_eq_v hd.toDedupDefs]
  by_cases h : a.length < b.length
  · have no : b.isPrefixOf a = false := by
      rw [Bool.eq_false_iff]; intro hp
      have := (List.isPrefixOf_iff_prefix.mp hp).length_le
      omega
    simp only [Int.ofNat_lt, h, decide_true, no]; rfl
  · simp only [Int.ofNat_lt, h, decide_false]
    show some _ = some _
    congr 2
    rw [Bool.eq_iff_iff, veq_iff, one_inj, List.isPrefixOf_iff_prefix]
    exact ⟨fun e => e ▸ List.take_prefix _ _, fun p => (List.prefix_iff_eq_take.mp p).symm⟩

theorem Den_chars_run (t : String) : Den defs reg (.s "chars") (.s t) = some (run t.toList) := by
  refine (Den_chars_obj hd.toBaseDefs (reg := reg) t).trans ?_
  rw [toV_q, List.map_map]; rfl

/-- text:starts says whether a text's characters start with another's. -/
theorem Den_starts (s t : String) (hs : s.toList.length < 2 ^ 63 - 1) :
    Den defs reg (.s "text:starts") (.q #[.s s, .s t]) = some (Mu.tv (t.toList.isPrefixOf s.toList)) := by
  have both := Den_each hd.toBaseDefs (reg := reg) (.s "chars") V.s (fun x => run x.toList) [s, t]
    fun x _ => Den_chars_run hd x
  rw [Den_def defs reg hd.starts, L.«text:starts», eC hd.base]
  simp only [compL]
  refine (congrArg (Option.bind · _) both).trans ?_
  exact Den_heads hd _ _ hs

/-- text:ends says whether a text's characters end with another's. -/
theorem Den_ends (s t : String) (hs : s.toList.length < 2 ^ 63 - 1) :
    Den defs reg (.s "text:ends") (.q #[.s s, .s t]) = some (Mu.tv (t.toList.isSuffixOf s.toList)) := by
  have both := Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COMP", .s "reverse", .s "chars"]) V.s
    (fun x => run x.toList.reverse) [s, t] fun x _ => by
      simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_chars_run hd]
      rw [eP hd.reverse (by decide)]
      simp [primOr, Mu.prim, Mu.seq, run]
  rw [Den_def defs reg hd.ends, L.«text:ends», eC hd.base]
  simp only [compL]
  refine (congrArg (Option.bind · _) both).trans ?_
  exact Den_heads hd _ _ (by simpa using hs)
end ends
end Theta
end Core
