import LambdaHost.Core.Hosts
/-
A BLOCK OF ADDRESSES (RFC 4291, section 2.3), AND WHETHER THE ADDRESS THAT A TEXT WRITES LIES IN ONE: net:in_block.
-/
namespace Core.Addresses
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on Den_quotient add_n sub_n mul_n div_n gt_n lt_n le_n eq_n len_n num Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs wv)
open Core.Theta (parts)

section
variable {defs : Defs} {reg : Reg} (hd : AddressDefs defs)
include hd

omit hd in
/-- **A block of addresses**: its first address, and how many of its first bits all of them have; without a number the one address. With points they are counted
from the 97th. -/
def block? (cs : List Char) : Option (List Nat × Nat) :=
  match parts '/' cs with
  | [a] => if (if ':' ∈ a then address a else quad a) = [] then none else some (if ':' ∈ a then address a else quad a, 128)
  | [a, n] =>
    if (if ':' ∈ a then address a else quad a) ≠ [] ∧ ((n ≠ [] ∧ n.all Char.isDigit = true) ∧ n.length ≤ 3) ∧ Join.digitsVal n + (if ':' ∈ a then 0 else 96) ≤ 128 then
      some (if ':' ∈ a then address a else quad a, Join.digitsVal n + if ':' ∈ a then 0 else 96) else none
  | _ => none

omit hd in
def blockV : Option (List Nat × Nat) → V
  | none => .q #[]
  | some (a, n) => .q #[bv a, .n n]

theorem Den_outer (x : List Nat) (n : List (List Char)) (b : Nat) (hb : b ≤ 96) (hn : ∀ p ps, n = p :: ps → ps = []) :
    Den defs reg (lam% S(A("COND"), A("null"), K(S()), S(A("COND"), S(A("COMP"), A("null"), N(1)), K(S()), S(A("COND"), S(A("COMP"), A("null"), N(2)), S(A("CONS"), N(1), K(N(128))), S(A("COND"), S(A("COND"), S(A("COMP"), A("net:alldigits"), N(1), N(2)), S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), A("length"), A("chars"), N(1), N(2)), K(N(3)))), K(A("F"))), S(A("COMP"), S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), N(2), K(N(128)))), A("id"), K(S())), S(A("CONS"), N(1), S(A("COMP"), A("+"), S(A("CONS"), S(A("COMP"), A("read:kind_int"), A("chars"), N(1), N(2)), N(3))))), K(S()))))))
      (.q #[bv x, wv n, .n b]) =
    some (blockV (match n with
      | [] => if x = [] then none else some (x, 128)
      | n :: _ => if x ≠ [] ∧ ((n ≠ [] ∧ n.all Char.isDigit = true) ∧ n.length ≤ 3) ∧ Join.digitsVal n + b ≤ 128 then some (x, Join.digitsVal n + b) else none)) := by
  have hD := hd.toDecDefs
  have s1 := one (defs := defs) (reg := reg) (bv x) [wv n, .n b]
  have s2 := two (defs := defs) (reg := reg) (bv x) (wv n) [.n b]
  have s3 := third (defs := defs) (reg := reg) (bv x) (wv n) (.n b) []
  have nx := run2 hD s1 (Den_null_v hd.toDedupDefs (x.map fun b : Nat => V.n b))
  rw [List.isEmpty_map, show x.isEmpty = decide (x = []) by cases x <;> rfl] at nx
  have nn := run2 hD s2 (Den_null_v hd.toDedupDefs (n.map fun p => V.s (String.ofList p)))
  rw [List.isEmpty_map] at nn
  refine when hD false (Den_null_v hd.toDedupDefs [bv x, wv n, .n b]) (fun h => by cases h) fun _ => ?_
  refine when hD _ nx (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    subst h
    cases n with
    | nil => simp only [ite_true]; exact const hD _ _
    | cons n ns => simp only [ne_eq, not_true_eq_false, false_and, ite_false]; exact const hD _ _
  have h := of_decide_eq_false h
  refine when hD _ nn (fun e => ?_) fun e => ?_
  · obtain rfl : n = [] := by simpa using e
    simp only [h, ite_false]
    exact both hD s1 (num hd.toDecDefs _ 128)
  cases n with
  | nil => cases e
  | cons n ns =>
    obtain rfl := hn n ns rfl
    simp only
    have f := one (defs := defs) (reg := reg) (.s (String.ofList n)) []
    have al := Numerals.Den_alldigits hd.toNumDefs (reg := reg) (String.ofList n)
    have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList n)
    rw [String.toList_ofList] at al c
    have ln := Den_length_v hd.toDedupDefs (reg := reg) (n.map ch)
    rw [List.length_map] at ln
    have t := Texts.andThen hd.toTextDefs (run3 hD s2 f al) fun _ => le_n hd.toDecDefs (run4 hD s2 f c ln) (num hd.toDecDefs _ 3)
    have q : ((!n.isEmpty && n.all Char.isDigit) && decide (n.length ≤ 3)) = decide ((n ≠ [] ∧ n.all Char.isDigit = true) ∧ n.length ≤ 3) := by
      rw [Bool.eq_iff_iff]; cases n <;> simp
    rw [q] at t
    refine when hD _ t (fun g => ?_) fun g => ?_
    · have g := of_decide_eq_true g
      have v := Compare.digitsVal_lt n (List.all_eq_true.mp g.1.2)
      have w := Nat.pow_le_pow_right (n := 10) (by decide) g.2
      have i := Numerals.Den_int hd.toNumDefs (reg := reg) n (List.all_eq_true.mp g.1.2) (by omega)
      have sum := add_n hd.toDecDefs (run4 hD s2 f c i) s3 (by omega)
      refine run2 hD (both hD s1 sum) ?_
      have y := two (defs := defs) (reg := reg) (bv x) (.n (Join.digitsVal n + b : Nat)) []
      refine when hD _ (le_n hd.toDecDefs y (num hd.toDecDefs _ 128)) (fun z => ?_) fun z => ?_
      · rw [ite_eq_left ⟨h, g, of_decide_eq_true z⟩]; exact eId hd.base _
      · rw [ite_eq_right fun a => of_decide_eq_false z a.2.2]; exact const hD _ _
    · rw [ite_eq_right fun a => of_decide_eq_false g a.2.1]; exact const hD _ _

theorem Den_block (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.s "net:block") (.s (String.ofList cs)) = some (blockV (block? cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.block]
  have pc := Theta.Den_pieces hd.cut (reg := reg) '/' (String.ofList cs)
  rw [String.toList_ofList] at pc
  have pc := run2 hD (both hD (const hD (ch '/') _) (eId hd.base _)) pc
  have ne := Theta.parts_some '/' cs
  have short : ∀ p ∈ parts '/' cs, p.length ≤ cs.length := part_short '/' cs
  unfold block?
  generalize parts '/' cs = ps at *
  cases ps with
  | nil => exact absurd rfl ne
  | cons a ps =>
    have la := short a (by simp)
    have len := Den_length_v hd.toDedupDefs (reg := reg) ((a :: ps).map fun p => V.s (String.ofList p))
    rw [List.length_map] at len
    have has := Den_has hd (reg := reg) a ':' (by omega)
    have f := one (defs := defs) (reg := reg) (V.s (String.ofList a)) (ps.map fun p => V.s (String.ofList p))
    have ad : Den defs reg (lam% S(A("COMP"), S(A("COND"), S(A("COMP"), A("text:contains"), S(A("CONS"), A("id"), K(A(":")))), A("net:address"), A("net:quad")), N(1))) (wv (a :: ps)) =
        some (bv (if ':' ∈ a then address a else quad a)) := run2 hD f (when hD _ has (fun h => by rw [ite_eq_left (of_decide_eq_true h)]; exact Den_address hd a (by omega))
          fun h => by rw [ite_eq_right (of_decide_eq_false h)]; exact Den_quad hd a)
    have bs : Den defs reg (lam% S(A("COMP"), S(A("COND"), S(A("COMP"), A("text:contains"), S(A("CONS"), A("id"), K(A(":")))), K(N(0)), K(N(96))), N(1))) (wv (a :: ps)) =
        some (.n ((if ':' ∈ a then 0 else 96 : Nat) : Int)) := run2 hD f (when hD _ has (fun h => by rw [ite_eq_left (of_decide_eq_true h)]; exact num hd.toDecDefs _ 0)
          fun h => by rw [ite_eq_right (of_decide_eq_false h)]; exact num hd.toDecDefs _ 96)
    have tl := Den_tl_v hd.toDedupDefs (reg := reg) (V.s (String.ofList a)) (ps.map fun p => V.s (String.ofList p))
    have t := le_n hd.toDecDefs len (num hd.toDecDefs _ 2)
    have b9 : (if ':' ∈ a then 0 else 96 : Nat) ≤ 96 := by split <;> omega
    match ps, t, tl, ad, bs with
    | [], t, tl, ad, bs => exact run3 hD pc (when hD _ t (fun _ => three hD ad tl bs) fun h => by simp at h) (Den_outer hd _ [] _ b9 fun _ _ h => by cases h)
    | [n], t, tl, ad, bs => exact run3 hD pc (when hD _ t (fun _ => three hD ad tl bs) fun h => by simp at h) (Den_outer hd _ [n] _ b9 fun _ _ h => (List.cons.inj h).2.symm)
    | n :: m :: ps, t, tl, ad, bs =>
      refine run3 hD pc (z := .q #[]) (when hD _ t (fun h => by simp at h) fun _ => const hD _ _) ?_
      exact when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun h => by cases h

omit hd in
/-- **Whether the address that a text says lies in a block**: its first bits are those of the block. -/
def inBlock (s b : List Char) : Bool :=
  match block? b with
  | none => false
  | some (x, n) => !(said s).isEmpty && decide ((said s).take n = x.take n)

omit hd in
theorem block_small (cs : List Char) (x : List Nat) (n : Nat) (h : block? cs = some (x, n)) : x.length = 128 ∧ n ≤ 128 := by
  have sz : ∀ a : List Char, (if ':' ∈ a then address a else quad a) = [] ∨ (if ':' ∈ a then address a else quad a).length = 128 := fun a => by
    split
    · exact address_length a
    · exact mapped_length _
  unfold block? at h
  split at h
  · rename_i a _
    have z := sz a
    generalize (if ':' ∈ a then address a else quad a) = q at h z
    by_cases e : q = []
    · rw [ite_eq_left e] at h; cases h
    · rw [ite_eq_right e] at h; have h := Prod.mk.inj (Option.some.inj h); rw [← h.1, ← h.2]; exact ⟨z.resolve_left e, Nat.le_refl _⟩
  · rename_i a m _
    have z := sz a
    generalize (if ':' ∈ a then address a else quad a) = q at h z
    generalize Join.digitsVal m + (if ':' ∈ a then 0 else 96) = k at h
    by_cases e : q ≠ [] ∧ ((m ≠ [] ∧ m.all Char.isDigit = true) ∧ m.length ≤ 3) ∧ k ≤ 128
    · rw [ite_eq_left e] at h; have h := Prod.mk.inj (Option.some.inj h); rw [← h.1, ← h.2]; exact ⟨z.resolve_left e.1, e.2.2⟩
    · rw [ite_eq_right e] at h; cases h
  · cases h

omit hd in
theorem bv_inj (a b : List Nat) : bv a = bv b ↔ a = b := by
  constructor
  · intro h
    exact (List.map_inj_right fun x y e => by have := V.n.inj e; omega).mp (congrArg Array.toList (V.q.inj h))
  · intro h; rw [h]

theorem Den_in_block (s b : List Char) (hs : s.length < 2 ^ 59) (hb : b.length < 2 ^ 59) :
    Den defs reg (.s "net:in_block") (.q #[.s (String.ofList s), .s (String.ofList b)]) = some (Mu.tv (inBlock s b)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.in_block]
  have a1 := run2 hD (one (reg := reg) (.s (String.ofList s)) [.s (String.ofList b)]) (Den_said hd s hs)
  have a2 := run2 hD (two (reg := reg) (.s (String.ofList s)) (.s (String.ofList b)) []) (Den_block hd b hb)
  refine run2 hD (both hD a1 a2) ?_
  have small := block_small b
  have len : said s = [] ∨ (said s).length = 128 := by
    unfold said
    simp only
    generalize (if address s = [] then host s else s) = h
    split
    · exact mapped_length _
    · exact address_length _
  unfold inBlock
  generalize said s = x at *
  generalize block? b = y at *
  have s1 := one (defs := defs) (reg := reg) (bv x) [blockV y]
  have s2 := two (defs := defs) (reg := reg) (bv x) (blockV y) []
  have nx := run2 hD s1 (Den_null_v hd.toDedupDefs (x.map fun b : Nat => V.n b))
  rw [List.isEmpty_map] at nx
  refine when hD _ nx (fun h => ?_) fun h => ?_
  · rw [h]; cases y <;> simp only [Bool.not_true, Bool.false_and] <;> exact const hD _ _
  cases y with
  | none => exact when hD true (run2 hD s2 (Den_null_v hd.toDedupDefs [])) (fun _ => const hD _ _) fun h => by cases h
  | some y =>
    obtain ⟨y, n⟩ := y
    obtain ⟨hy, hn⟩ := small y n rfl
    have hx := len.resolve_left (by rintro rfl; cases h)
    simp only [h, Bool.not_false, Bool.true_and]
    refine when hD false (run2 hD s2 (Den_null_v hd.toDedupDefs [bv y, .n n])) (fun h => by cases h) fun _ => ?_
    have t1 := Den_take hd.onBase (reg := reg) (x.map fun b : Nat => V.n b) n (by rw [List.length_map]; omega)
    have t2 := Den_take hd.onBase (reg := reg) (y.map fun b : Nat => V.n b) n (by rw [List.length_map]; omega)
    rw [← List.map_take] at t1 t2
    have := run2 hD (both hD (run2 hD (both hD s1 (run2 hD s2 (two _ _ []))) t1) (run2 hD s2 t2)) (Den_eq_v hd.toDedupDefs _ _)
    refine this.trans (congrArg (fun b => some (Mu.tv b)) ?_)
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    exact bv_inj _ _

omit hd in
/-- **For addresses of four numbers the test is that of a network**: the address and the block are the same number once the bits that the block leaves free
are taken off. -/
theorem in_network (s b : List Char) (v w n : Nat) (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) (hn : n ≤ 32)
    (hs : said s = mapped (some v)) (hb : block? b = some (mapped (some w), n + 96)) : inBlock s b = decide (v / 2 ^ (32 - n) = w / 2 ^ (32 - n)) := by
  have t : ∀ x, (mapped (some x)).take (n + 96) = among4 ++ (bits 32 x).take n := fun x => by
    have l : among4.length = 96 := rfl
    rw [mapped, List.take_append, l, List.take_of_length_le (by rw [l]; omega), show n + 96 - 96 = n by omega]
  have e : n + (32 - n) = 32 := by omega
  have k := bits_take n (32 - n) v w (by rw [e]; exact hv) (by rw [e]; exact hw)
  rw [e] at k
  rw [inBlock, hb, hs]
  simp only
  rw [t, t, show (mapped (some v)).isEmpty = false from rfl, Bool.not_false, Bool.true_and]
  exact decide_eq_decide.mpr (by rw [List.append_cancel_left_eq]; exact k)

end
end Core.Addresses
