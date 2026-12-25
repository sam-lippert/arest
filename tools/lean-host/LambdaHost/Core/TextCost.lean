import LambdaHost.Core.SortCost
/-
WHAT A VALUE'S TEXT TAKES IN STEPS OF THE MU. rmap:vtext answers a text no other value has (DS.vt), which a sort and a
keyed lookup compare. A text takes 80 steps, a number 76, and a sequence 60 beside its members' (vtK, k_vtext), however
long the text.
-/
namespace Core
open Mu Algebra

mutual
/-- The steps rmap:vtext takes at an object. -/
def vtK : Obj → Nat
  | .a _ => 80
  | .n _ => 76
  | .q xs => 60 + vtKs xs
/-- Its members'. -/
def vtKs : List Obj → Nat
  | [] => 0
  | x :: xs => vtK x + vtKs xs
end

theorem vtKs_eq : ∀ xs : List Obj, vtKs xs = (xs.map vtK).sum
  | [] => by simp [vtKs]
  | x :: xs => by simp [vtKs, vtKs_eq xs]

section text
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem k_implode (sep : String) (ps : List V) (h : ∀ p ∈ ps, isAtomV p = true) :
    DenK defs reg (.s "implode") (.q #[.s sep, .q ps.toArray]) = some (.s (sep.intercalate (ps.map txt)), 1) := by
  rw [kP hd.implode (by decide), Den_implode hd sep ps h]; rfl

theorem k_atom (x : V) : DenK defs reg (.s "atom") x = some (Mu.tv (isAtomV x), 1) := by
  rw [kP hd.atom (by decide), Den_atom hd]; rfl

theorem k_chars (t : String) : DenK defs reg (.s "chars") (.s t) =
    some (.q (t.toList.map fun c => V.s (String.singleton c)).toArray, 1) := by
  rw [kP hd.chars (by decide), Den_chars hd]; rfl

theorem k_isnum (x : V) (hx : isAtomV x = true) :
    DenK defs reg (.s "system:isnum") x = some (Mu.tv !veq x (.s (txt x)), 37) := by
  have hi := k_implode hd (reg := reg) "" [x] (by simpa using hx)
  have he : "".intercalate ([x].map txt) = txt x := by simp
  rw [he] at hi
  rw [kD hd.isnum, isnum_body]
  simp only [kC hd.base, kS hd.base, kK hd.base, kId hd.base, Steps.compR, seqK, hi, k_eq hd, k_not hd,
    Option.bind_some, Option.map_some, List.length_cons, List.length_nil]

/-- rmap:vtext: vtK. -/
theorem k_vtext : ∀ o : Obj, DenK defs reg (.s "rmap:vtext") o.toV = some (.s (DS.vt o), vtK o)
  | .a s => by
    refine value_of (w := .s ("".intercalate ([V.s "s", .n (s.toList.map fun c => V.s (String.singleton c)).length,
      .s ":", .s s].map txt))) ?_ (Den_vtext hd (.a s))
    have hi := k_implode hd (reg := reg) "" [.s "s", .n (s.toList.map fun c => V.s (String.singleton c)).length, .s ":",
      .s s] (by simp [isAtomV])
    have hq : veq (.s s) (.s (txt (.s s))) = true := by simp [veq, txt]
    rw [kD hd.vtext, vtext_body, kIf hd.base, Obj.toV, k_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, ite_true]
    rw [kIf hd.base, k_isnum hd _ rfl, hq]
    simp only [isT_tv, Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false]
    simp only [vtS, kC hd.base, kS hd.base, kK hd.base, kId hd.base, Steps.compR, seqK, k_chars hd, k_length hd, hi,
      Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
    rfl
  | .n k => by
    refine value_of (w := .s ("".intercalate ([V.s "n", .n k, .s ";"].map txt))) ?_ (Den_vtext hd (.n k))
    have hi := k_implode hd (reg := reg) "" [.s "n", .n k, .s ";"] (by simp [isAtomV])
    have hq : veq (.n k) (.s (txt (.n k))) = false := by simp [veq]
    rw [kD hd.vtext, vtext_body, kIf hd.base, Obj.toV, k_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, ite_true]
    rw [kIf hd.base, k_isnum hd _ rfl, hq]
    simp only [isT_tv, Option.bind_some, Bool.not_false, ite_true]
    simp only [vtN, kC hd.base, kS hd.base, kK hd.base, kId hd.base, Steps.compR, seqK, hi, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
    rfl
  | .q xs => by
    have ih : seqK (DenK defs reg (.s "rmap:vtext")) (Obj.toVL xs) =
        some (xs.map (fun x => V.s (DS.vt x)), vtKs xs) := by
      rw [toVL_eq, seqK_map, vtKs_eq]
      exact seqK_each _ _ _ xs fun x hx => k_vtext x
    have hi := k_implode hd (reg := reg) "" (.s "q" :: .n (Obj.toVL xs).length :: .s ":" ::
      xs.map fun x => V.s (DS.vt x)) (by simp [isAtomV])
    refine value_of (w := .s ("".intercalate ((V.s "q" :: .n (Obj.toVL xs).length :: .s ":" ::
      xs.map fun x => V.s (DS.vt x)).map txt))) ?_ (Den_vtext hd (.q xs))
    rw [kD hd.vtext, vtext_body, kIf hd.base, Obj.toV, k_atom hd]
    simp only [isAtomV, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    simp only [vtQ, kC hd.base, kS hd.base, kK hd.base, kA hd.base, Steps.compR, seqK, ih, k_apndl hd, k_length hd, hi,
      Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
    simp only [vtK]
    congr 2
    omega
termination_by o => sizeOf o
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hx
  omega

end text

end Core
