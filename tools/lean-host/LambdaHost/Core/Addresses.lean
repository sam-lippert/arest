import LambdaHost.Core.TextTests
import LambdaHost.Core.Naturals
/-
ADDRESSES OF THE INTERNET, AS THE URL STANDARD READS A HOST AND RFC 4291 WRITES AN ADDRESS.
-/
namespace Core.Addresses
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on Den_quotient add_n sub_n mul_n div_n gt_n lt_n le_n eq_n len_n num Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs)
open Core.Theta (parts)

structure AddressDefs (defs : Defs) : Prop extends TextDefs defs where
  bits16 : defs["net:bits16"]? = some L.«net:bits16»
  digs : defs["net:digits"]? = some L.«net:digits»
  horner : defs["net:horner"]? = some L.«net:horner»
  numbered : defs["net:numbered"]? = some L.«net:numbered»
  radix : defs["net:radix"]? = some L.«net:radix»
  numeral : defs["net:number"]? = some L.«net:number»
  octet : defs["net:octet"]? = some L.«net:octet»
  lastly : defs["net:last"]? = some L.«net:last»
  joined : defs["net:joined"]? = some L.«net:joined»
  bits32 : defs["net:bits32"]? = some L.«net:bits32»
  mapped : defs["net:mapped"]? = some L.«net:mapped»
  quad : defs["net:quad"]? = some L.«net:quad»
  labels : defs["net:labels"]? = some L.«net:labels»
  inet : defs["net:inet"]? = some L.«net:inet»
  hextet : defs["net:hextet"]? = some L.«net:hextet»
  groups : defs["net:groups"]? = some L.«net:groups»
  upto : defs["net:upto_empty"]? = some L.«net:upto_empty»
  filled : defs["net:filled"]? = some L.«net:filled»
  colons : defs["net:colons"]? = some L.«net:colons»
  address : defs["net:address"]? = some L.«net:address»
  spaceless : defs["net:spaceless"]? = some L.«net:spaceless»
  until_ : defs["net:until"]? = some L.«net:until»
  unslashed : defs["net:unslashed"]? = some L.«net:unslashed»
  authority : defs["net:authority"]? = some L.«net:authority»
  after_colon : defs["net:after_colon"]? = some L.«net:after_colon»
  unported : defs["net:unported"]? = some L.«net:unported»
  decoded : defs["net:decoded"]? = some L.«net:decoded»
  undone : defs["net:undone"]? = some L.«net:undone»
  host : defs["net:host"]? = some L.«net:host»
  said : defs["net:said"]? = some L.«net:said»
  block : defs["net:block"]? = some L.«net:block»
  in_block : defs["net:in_block"]? = some L.«net:in_block»

/-! ## The numbers of an address -/

def HEX : List Char := "0123456789abcdef".toList

/-- What a character is as a hexadecimal digit, one more than it is, and 0 where it is none. -/
def dig (c : Char) : Nat := Numerals.place c.toLower HEX

/-- A number's value from its digits, each one more than it is; past 32 bits it stays as it is. -/
def horner (r : Nat) (ds : List Nat) : Nat := ds.foldl (fun a d => if 4294967295 < a then a else r * a + (d - 1)) 0

/-- The same with nothing left out. -/
def value (r : Nat) (ds : List Nat) : Nat := ds.foldl (fun a d => r * a + (d - 1)) 0

theorem value_from (r : Nat) (hr : 1 ≤ r) (ds : List Nat) : ∀ a, a ≤ ds.foldl (fun a d => r * a + (d - 1)) a := by
  induction ds with
  | nil => intro a; exact Nat.le_refl _
  | cons d ds ih =>
    intro a
    refine Nat.le_trans ?_ (ih _)
    show a ≤ r * a + (d - 1)
    have := Nat.mul_le_mul_right a hr
    omega

/-- **A number that fits in 32 bits is read exactly, and one that does not is never taken for one that does.** -/
theorem horner_value (r : Nat) (hr : 1 ≤ r) (ds : List Nat) :
    (value r ds ≤ 4294967295 → horner r ds = value r ds) ∧ (4294967295 < value r ds → 4294967295 < horner r ds) := by
  have stay : ∀ (ds : List Nat) a, 4294967295 < a → ds.foldl (fun a d => if 4294967295 < a then a else r * a + (d - 1)) a = a := by
    intro ds
    induction ds with
    | nil => intro a _; rfl
    | cons d ds ih => intro a h; rw [List.foldl_cons, ite_eq_left h]; exact ih a h
  suffices ∀ (ds : List Nat) a, (ds.foldl (fun a d => r * a + (d - 1)) a ≤ 4294967295 →
        ds.foldl (fun a d => if 4294967295 < a then a else r * a + (d - 1)) a = ds.foldl (fun a d => r * a + (d - 1)) a) ∧
      (4294967295 < ds.foldl (fun a d => r * a + (d - 1)) a → 4294967295 < ds.foldl (fun a d => if 4294967295 < a then a else r * a + (d - 1)) a) from this ds 0
  intro ds
  induction ds with
  | nil => intro a; exact ⟨fun _ => rfl, fun h => h⟩
  | cons d ds ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons]
    by_cases h : 4294967295 < a
    · rw [ite_eq_left h, stay ds a h]
      have := value_from r hr (d :: ds) a
      rw [List.foldl_cons] at this
      exact ⟨fun g => by omega, fun _ => h⟩
    · rw [ite_eq_right h]; exact ih _

theorem horner_bound (r : Nat) (hr : r ≤ 16) (ds : List Nat) (hd : ∀ d ∈ ds, d ≤ r) : horner r ds < 2 ^ 40 := by
  suffices ∀ (ds : List Nat) a, (∀ d ∈ ds, d ≤ r) → a < 2 ^ 40 → ds.foldl (fun a d => if 4294967295 < a then a else r * a + (d - 1)) a < 2 ^ 40 from this ds 0 hd (by decide)
  intro ds
  induction ds with
  | nil => intro a _ h; exact h
  | cons d ds ih =>
    intro a hd h
    rw [List.foldl_cons]
    refine ih _ (fun d m => hd d (List.mem_cons_of_mem _ m)) ?_
    split
    · exact h
    · have := hd d (by simp)
      have := Nat.mul_le_mul hr (show a ≤ 4294967295 by omega)
      omega

section
variable {defs : Defs} {reg : Reg} (hd : AddressDefs defs)
include hd

theorem Den_digits (cs : List Char) : Den defs reg (.s "net:digits") (chs cs) = some (.q (cs.map fun c => V.n (dig c : Nat)).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.digs]
  exact Theta.Den_each hd.toBaseDefs (reg := reg) _ ch (fun c => V.n (dig c : Nat)) cs fun c _ =>
    run2 hD (both hD (Letters.Den_down hd.toCaseDefs c) (const hD _ _)) (Numerals.Den_idx hd.toNumDefs c.toLower HEX (by decide))

theorem Den_backward (l : List V) : Den defs reg (.s "reverse") (.q l.toArray) = some (.q l.reverse.toArray) := by
  rw [eP hd.cut.reverse (by decide)]
  simp [primOr, Mu.prim, Mu.seq]

/-- A radix beside a digit, as net:horner takes them. -/
abbrev rd (r d : Nat) : V := .q #[.n r, .n d]

theorem Den_step (r d a : Nat) (hr : r ≤ 16) (hd0 : 0 < d) (hdr : d ≤ 16) (ha : a < 2 ^ 40) :
    Den defs reg (.s "net:horner") (.q #[rd r d, .n a]) = some (.n (if 4294967295 < a then a else r * a + (d - 1) : Nat)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.horner]
  have s1 := one (defs := defs) (reg := reg) (rd r d) [.n a]
  have s2 := two (defs := defs) (reg := reg) (rd r d) (.n a) []
  refine when hD (decide (4294967295 < a)) (gt_n hd.toDecDefs s2 (num hd.toDecDefs _ 4294967295)) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (of_decide_eq_true h)]; exact s2
  · have h := of_decide_eq_false h
    rw [ite_eq_right h]
    have := Nat.mul_le_mul hr (show a ≤ 4294967295 by omega)
    exact add_n hd.toDecDefs (mul_n hd.toDecDefs (run2 hD s1 (one _ _)) s2 (by omega)) (sub_n hd.toDecDefs (run2 hD s1 (two _ _ [])) (num hd.toDecDefs _ 1) hd0 (by omega)) (by omega)

/-- **net:horner over the digits of a number**, the last of them first, from 0. -/
theorem Den_horner (r : Nat) (ds : List Nat) (hr : r ≤ 16) (h : ∀ d ∈ ds, 0 < d ∧ d ≤ r) :
    Den defs reg (.q #[.s "INSERT", .s "net:horner"]) (.q (ds.reverse.map (fun d => rd r d) ++ [V.n 0]).toArray) = some (.n (horner r ds)) := by
  rw [Den_insert defs reg hd.insert]
  suffices ∀ (es : List Nat), (∀ d ∈ es, 0 < d ∧ d ≤ r) → insL (Den defs reg) (.s "net:horner") (es.map (fun d => rd r d) ++ [V.n 0]) =
      some (.n (horner r es.reverse)) by
    have := this ds.reverse fun d m => h d (List.mem_reverse.mp m)
    rwa [List.reverse_reverse] at this
  intro es
  induction es with
  | nil => intro _; rfl
  | cons d es ih =>
    intro h
    have t := ih fun d m => h d (List.mem_cons_of_mem _ m)
    have b := horner_bound r hr es.reverse fun d m => (h d (List.mem_cons_of_mem _ (List.mem_reverse.mp m))).2
    have st := Den_step hd (reg := reg) r d (horner r es.reverse) hr (h d (by simp)).1 (Nat.le_trans (h d (by simp)).2 hr) b
    have e : horner r (d :: es).reverse = if 4294967295 < horner r es.reverse then horner r es.reverse else r * horner r es.reverse + (d - 1) := by
      rw [List.reverse_cons, horner, List.foldl_append]; rfl
    rw [e, ← st]
    rw [List.map_cons, List.cons_append]
    exact insL_on (by simp) t

omit hd in
/-- A number, or none. -/
def opt : Option Nat → V
  | none => .q #[]
  | some n => .q #[.n n]

/-- The value of digits in a radix, where each of them is one of it. -/
def numbered (r : Nat) (ds : List Nat) : Option Nat := if ds.all (fun d => decide (0 < d) && decide (d ≤ r)) then some (horner r ds) else none

theorem Den_numbered (r : Nat) (ds : List Nat) (hr : r ≤ 16) :
    Den defs reg (.s "net:numbered") (.q (ds.map fun d => rd r d).toArray) = some (opt (numbered r ds)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.numbered]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) _ (fun d => rd r d) (fun d => Mu.tv (decide (0 < d) && decide (d ≤ r))) ds fun d _ =>
    Texts.andThen hd.toTextDefs (gt_n hd.toDecDefs (two (.n r) (.n d) []) (num hd.toDecDefs _ 0)) fun _ => le_n hd.toDecDefs (two (.n r) (.n d) []) (one (.n r) [.n d])
  have an := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) (ds.map fun d => decide (0 < d) && decide (d ≤ r))
  rw [List.map_map, List.all_map, show (id ∘ fun d => decide (0 < d) && decide (d ≤ r)) = fun d => decide (0 < d) && decide (d ≤ r) from rfl] at an
  unfold numbered
  refine when hD _ (run2 hD al an) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]
    have h : ∀ d ∈ ds, 0 < d ∧ d ≤ r := fun d m => by have := List.all_eq_true.mp h d m; simpa using this
    have rv := Den_backward hd (reg := reg) (ds.map fun d => rd r d)
    rw [← List.map_reverse] at rv
    exact single hD (run3 hD (both hD rv (num hd.toDecDefs _ 0)) (Den_apndr' hd.toDedupDefs _ _) (Den_horner hd r ds hr h))
  · rw [ite_eq_right (by rw [show (ds.all fun d => decide (0 < d) && decide (d ≤ r)) = false from h]; decide)]
    exact const hD _ _

omit hd in
/-- The radix of a number as it is written, and its digits. -/
def radix : List Char → Nat × List Char
  | ['0'] => (10, ['0'])
  | '0' :: x :: cs => if x = 'x' ∨ x = 'X' then (16, cs) else (8, x :: cs)
  | cs => (10, cs)

omit hd in
/-- **A number between the points of a host, as the URL Standard reads it**: in sixteens after 0x, in eights after another 0, and in tens otherwise. -/
def number? (cs : List Char) : Option Nat := if cs = [] then none else numbered (radix cs).1 ((radix cs).2.map dig)

theorem Den_radix (cs : List Char) : Den defs reg (.s "net:radix") (chs cs) = some (.q #[.n (radix cs).1, chs (radix cs).2]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.radix]
  have n := Den_null_v hd.toDedupDefs (reg := reg) (cs.map ch)
  rw [List.isEmpty_map] at n
  refine when hD _ n (fun h => ?_) fun h => ?_
  · obtain rfl : cs = [] := by simpa using h
    exact both hD (num hd.toDecDefs _ 10) (eId hd.base _)
  cases cs with
  | nil => cases h
  | cons c cs =>
    have q := run2 hD (both hD (one (reg := reg) (ch c) (cs.map ch)) (const hD (ch '0') _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [Numerals.veq_ch] at q
    refine when hD _ q (fun z => ?_) fun z => ?_
    · obtain rfl := of_decide_eq_true z
      refine run2 hD (Den_tl_v hd.toDedupDefs (ch '0') (cs.map ch)) ?_
      have n := Den_null_v hd.toDedupDefs (reg := reg) (cs.map ch)
      rw [List.isEmpty_map] at n
      refine when hD _ n (fun h => ?_) fun h => ?_
      · obtain rfl : cs = [] := by simpa using h
        exact both hD (num hd.toDecDefs _ 10) (const hD _ _)
      cases cs with
      | nil => cases h
      | cons x cs =>
        have m := run2 hD (both hD (one (ch x) (cs.map ch)) (const hD _ _)) (Texts.Den_among hd.toTextDefs (reg := reg) [x] ["x", "X"])
        have e : Texts.among [x] ["x", "X"] = decide (x = 'x' ∨ x = 'X') := by
          rw [Bool.eq_iff_iff]
          simp only [Texts.among, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
          constructor <;> rintro (h | h)
          · exact Or.inl (List.cons.inj h).1.symm
          · exact Or.inr (List.cons.inj h).1.symm
          · exact Or.inl (by rw [h]; rfl)
          · exact Or.inr (by rw [h]; rfl)
        rw [e] at m
        have r : radix ('0' :: x :: cs) = if x = 'x' ∨ x = 'X' then (16, cs) else (8, x :: cs) := rfl
        rw [r]
        refine when hD _ m (fun h => ?_) fun h => ?_
        · rw [ite_eq_left (of_decide_eq_true h)]; exact both hD (num hd.toDecDefs _ 16) (Den_tl_v hd.toDedupDefs (ch x) (cs.map ch))
        · rw [ite_eq_right (of_decide_eq_false h)]; exact both hD (num hd.toDecDefs _ 8) (eId hd.base _)
    · have z := of_decide_eq_false z
      have r : radix (c :: cs) = (10, c :: cs) := by
        unfold radix
        split
        · rename_i h; exact absurd (List.cons.inj h).1 z
        · rename_i h; exact absurd (List.cons.inj h).1 z
        · rfl
      rw [r]; exact both hD (num hd.toDecDefs _ 10) (eId hd.base _)

omit hd in
theorem radix_small (cs : List Char) : (radix cs).1 ≤ 16 ∧ 1 ≤ (radix cs).1 := by
  unfold radix; split
  · exact ⟨show 10 ≤ 16 by decide, show 1 ≤ 10 by decide⟩
  · split
    · exact ⟨Nat.le_refl 16, show 1 ≤ 16 by decide⟩
    · exact ⟨show 8 ≤ 16 by decide, show 1 ≤ 8 by decide⟩
  · exact ⟨show 10 ≤ 16 by decide, show 1 ≤ 10 by decide⟩

theorem Den_number (cs : List Char) : Den defs reg (.s "net:number") (.s (String.ofList cs)) = some (opt (number? cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.numeral]
  have q := run2 hD (both hD (eId hd.base _) (const hD (.s "") (.s (String.ofList cs)))) (Den_eq_v (reg := reg) hd.toDedupDefs _ _)
  rw [show (V.s "") = .s (String.ofList []) from rfl, Texts.veq_text] at q
  unfold number?
  refine when hD _ q (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (of_decide_eq_true h)]; exact const hD _ _
  · rw [ite_eq_right (of_decide_eq_false h)]
    have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
    rw [String.toList_ofList] at c
    have di := Den_distl_v hd.toDedupDefs (reg := reg) (.n (radix cs).1) (((radix cs).2.map dig).map fun d : Nat => V.n d)
    have dg := Den_digits hd (reg := reg) (radix cs).2
    rw [show ((radix cs).2.map fun c => V.n (dig c : Nat)) = ((radix cs).2.map dig).map fun d : Nat => V.n d by rw [List.map_map]; rfl] at dg
    have nb := Den_numbered hd (reg := reg) (radix cs).1 ((radix cs).2.map dig) (radix_small cs).1
    rw [show ((radix cs).2.map dig).map (fun d => rd (radix cs).1 d) = (((radix cs).2.map dig).map fun d : Nat => V.n d).map fun y => V.q #[.n (radix cs).1, y] by
      rw [List.map_map, List.map_map, List.map_map]; rfl] at nb
    exact run5 hD c (Den_radix hd cs) (both hD (one _ [_]) (run2 hD (two _ _ []) dg)) di nb

omit hd in
/-- The same where colons part the address: written in tens, and with no 0 before it. -/
def octet? (cs : List Char) : Option Nat := if (!cs.isEmpty && cs.all Char.isDigit) && (!decide (1 < cs.length) || !decide (cs.head? = some '0')) then number? cs else none

theorem Den_octet (cs : List Char) : Den defs reg (.s "net:octet") (.s (String.ofList cs)) = some (opt (octet? cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.octet]
  have a := Numerals.Den_alldigits hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at a
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  have len : Den defs reg (.q #[.s "COMP", .s "length", .s "chars"]) (.s (String.ofList cs)) = some (.n cs.length) := by
    have := len_n hd.toDecDefs c
    rwa [List.length_map] at this
  have g := gt_n hd.toDecDefs len (num hd.toDecDefs _ 1)
  unfold octet?
  have t := Texts.andThen hd.toTextDefs a (b := !decide (1 < cs.length) || !decide (cs.head? = some '0')) (g := .q #[.s "COND", _, .q #[.s "COMP", .s "not", _], .q #[.s "CONST", .s "T"]]) fun h => by
    refine when hD _ g (fun l => ?_) fun l => ?_
    · rw [l, Bool.not_true, Bool.false_or]
      cases cs with
      | nil => cases h
      | cons x cs =>
        have q := run2 hD (both hD (run2 hD c (one (ch x) (cs.map ch))) (const hD (ch '0') _)) (Den_eq_v hd.toDedupDefs _ _)
        rw [Numerals.veq_ch] at q
        have := run2 hD q (Den_not_v hd.toDedupDefs _)
        rwa [show decide (x = '0') = decide ((x :: cs).head? = some '0') from decide_eq_decide.mpr (by simp)] at this
    · rw [l]; exact const hD _ _
  refine when hD _ t (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]; exact Den_number hd cs
  · rw [ite_eq_right (by rw [h]; decide)]; exact const hD _ _

/-! ## The address that they write -/

omit hd in
/-- Bytes as one number, the first of them the greatest. -/
def bytes (ns : List Nat) : Nat := ns.foldl (fun a b => b + 256 * a) 0

omit hd in
theorem bytes_lt (ns : List Nat) (h : ∀ n ∈ ns, n ≤ 255) : bytes ns < 256 ^ ns.length := by
  suffices ∀ (ns : List Nat) (a k : Nat), (∀ n ∈ ns, n ≤ 255) → a < 256 ^ k → ns.foldl (fun a b => b + 256 * a) a < 256 ^ (k + ns.length) by
    have := this ns 0 0 h (by decide)
    rwa [Nat.zero_add] at this
  intro ns
  induction ns with
  | nil => intro a k _ h; exact h
  | cons n ns ih =>
    intro a k h ha
    have := ih (n + 256 * a) (k + 1) (fun n m => h n (List.mem_cons_of_mem _ m)) (by
      have := h n (by simp)
      rw [Nat.pow_succ]; omega)
    rw [List.foldl_cons, List.length_cons, show k + (ns.length + 1) = k + 1 + ns.length by omega]
    exact this

omit hd in
/-- **The address that one to four numbers write**: each but the last is a byte, and the last stands for all the bytes that they leave. -/
def joined (ls : List (Option Nat)) : Option Nat :=
  let ns := ls.map (·.getD 0)
  if ls.any (·.isNone) then none
  else if ns.dropLast.all (fun n => decide (n ≤ 255)) && decide (ns.getLast?.getD 0 < 256 ^ (5 - ns.length)) then
    some (bytes ns.dropLast * 256 ^ (5 - ns.length) + ns.getLast?.getD 0)
  else none

theorem Den_lastly (l : List V) (h1 : 1 ≤ l.length) (h4 : l.length ≤ 4) : Den defs reg (.s "net:last") (.q l.toArray) = some (.n (256 ^ (5 - l.length) : Nat)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.lastly]
  have s := sub_n hd.toDecDefs (Den_length_v hd.toDedupDefs (reg := reg) l |> fun h => h) (num hd.toDecDefs _ 1) h1 (by omega)
  have d := Den_drop hd.toDedupDefs (reg := reg) [.n 4294967296, .n 16777216, .n 65536, .n 256] (l.length - 1) (by simp; omega) (by simp)
  refine run3 hD (both hD (const hD _ _) s) d ?_
  rcases (by omega : l.length = 1 ∨ l.length = 2 ∨ l.length = 3 ∨ l.length = 4) with e | e | e | e <;> rw [e]
  · exact one (.n 4294967296) [.n 16777216, .n 65536, .n 256]
  · exact one (.n 16777216) [.n 65536, .n 256]
  · exact one (.n 65536) [.n 256]
  · exact one (.n 256) []

theorem Den_bytes (ns : List Nat) (h : ∀ n ∈ ns, n ≤ 255) (hl : ns.length ≤ 4) :
    Den defs reg (.q #[.s "INSERT", .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "CONST", .n 256], .n 2]]]]])
      (.q (ns.reverse.map (fun n : Nat => V.n n) ++ [V.n 0]).toArray) = some (.n (bytes ns)) := by
  rw [Den_insert defs reg hd.insert]
  suffices ∀ (es : List Nat), (∀ d ∈ es, d ≤ 255) → es.length ≤ 4 → insL (Den defs reg) _ (es.map (fun n : Nat => V.n n) ++ [V.n 0]) = some (.n (bytes es.reverse)) by
    have := this ns.reverse (fun d m => h d (List.mem_reverse.mp m)) (by simpa using hl)
    rwa [List.reverse_reverse] at this
  intro es
  induction es with
  | nil => intro _ _; rfl
  | cons d es ih =>
    intro h hl
    have hl : es.length + 1 ≤ 4 := hl
    have t := ih (fun d m => h d (List.mem_cons_of_mem _ m)) (by omega)
    have b := bytes_lt es.reverse fun d m => h d (List.mem_cons_of_mem _ (List.mem_reverse.mp m))
    rw [List.length_reverse] at b
    have b4 := Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (n := 256) (by decide) (show es.length ≤ 3 by omega))
    have h0 := h d (by simp)
    have e : bytes (d :: es).reverse = d + 256 * bytes es.reverse := by rw [List.reverse_cons, bytes, List.foldl_append]; rfl
    have st := add_n hd.toDecDefs (one (defs := defs) (reg := reg) (.n d) [.n (bytes es.reverse)]) (mul_n hd.toDecDefs (num hd.toDecDefs _ 256) (two (.n d) (.n (bytes es.reverse)) []) (by omega)) (by omega)
    rw [e, ← st]
    rw [List.map_cons, List.cons_append]
    exact insL_on (by simp) t

theorem Den_joined (ls : List (Option Nat)) (h1 : 1 ≤ ls.length) (h4 : ls.length ≤ 4) (small : ∀ l ∈ ls, ∀ n, l = some n → n < 2 ^ 62) :
    Den defs reg (.s "net:joined") (.q (ls.map opt).toArray) = some (opt (joined ls)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.joined]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "null") opt (fun l => Mu.tv l.isNone) ls fun l _ => by
    cases l with
    | none => exact Den_null_v hd.toDedupDefs []
    | some n => exact Den_null_v hd.toDedupDefs [.n n]
  have any := Texts.Den_ors hd.toTextDefs (reg := reg) (ls.map (·.isNone))
  rw [List.map_map, List.any_map, show (id ∘ fun l : Option Nat => l.isNone) = fun l => l.isNone from rfl] at any
  unfold joined
  simp only
  refine when hD _ (run2 hD al any) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]; exact const hD _ _
  rw [ite_eq_right (by rw [h]; decide)]
  have held : ∀ l ∈ ls, l = some (l.getD 0) := fun l m => by
    cases l with
    | none => exact absurd (List.any_eq_true.mpr ⟨none, m, rfl⟩) (by rw [h]; decide)
    | some n => rfl
  have al1 := Theta.Den_each hd.toBaseDefs (reg := reg) (.n 1) opt (fun l => V.n (l.getD 0 : Nat)) ls fun l m => by rw [held l m]; exact one _ _
  rw [show (ls.map fun l => V.n (l.getD 0 : Nat)) = (ls.map (·.getD 0)).map fun n : Nat => V.n n by rw [List.map_map]; rfl] at al1
  refine run2 hD al1 ?_
  have fits : ∀ n ∈ ls.map (·.getD 0), n < 2 ^ 62 := fun n m => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp m
    exact small l hl _ (held l hl)
  rw [show ls.length = (ls.map (·.getD 0)).length by simp] at h1 h4
  generalize ls.map (·.getD 0) = ns at *
  clear al any al1 held h small
  cases ns with
  | nil => simp at h1
  | cons n ns =>
    have dl := Den_tlr_v hd.toDedupDefs (reg := reg) (.n n) (ns.map fun n : Nat => V.n n)
    rw [show (V.n n :: ns.map fun n : Nat => V.n n) = (n :: ns).map fun n : Nat => V.n n from rfl, ← List.map_dropLast] at dl
    have la : Den defs reg (.s "1r") (.q ((n :: ns).map fun n : Nat => V.n n).toArray) = some (.n ((n :: ns).getLast?.getD 0 : Nat)) := by
      refine (Den_1r hd.toDedupDefs (reg := reg) (.n n) (ns.map fun n : Nat => V.n n)).trans (congrArg some ?_)
      have := List.getLast_map (f := fun n : Nat => V.n n) (l := n :: ns) (by simp)
      rw [List.getLast?_eq_some_getLast (by simp)]; exact this
    have sp := Den_lastly hd (reg := reg) ((n :: ns).map fun n : Nat => V.n n) (by simpa using h1) (by simpa using h4)
    rw [List.length_map] at sp
    have le := Theta.Den_each hd.toBaseDefs (reg := reg) _ (fun n : Nat => V.n n) (fun n => Mu.tv (decide (n ≤ 255))) (n :: ns).dropLast fun n _ => le_n hd.toDecDefs (eId hd.base _) (num hd.toDecDefs _ 255)
    have an := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) ((n :: ns).dropLast.map fun n => decide (n ≤ 255))
    rw [List.map_map, List.all_map, show (id ∘ fun n : Nat => decide (n ≤ 255)) = fun n => decide (n ≤ 255) from rfl] at an
    have t := Texts.andThen hd.toTextDefs (run2 hD dl (run2 hD le an)) fun _ => lt_n hd.toDecDefs la sp
    refine when hD _ t (fun h => ?_) fun h => ?_
    · rw [ite_eq_left h]
      obtain ⟨b, l⟩ := Bool.and_eq_true_iff.mp h
      have b : ∀ m ∈ (n :: ns).dropLast, m ≤ 255 := fun m hm => by have := List.all_eq_true.mp b m hm; simpa using this
      have rv := Den_backward hd (reg := reg) ((n :: ns).dropLast.map fun n : Nat => V.n n)
      rw [← List.map_reverse] at rv
      have by_ := run3 hD (both hD (run2 hD dl rv) (num hd.toDecDefs _ 0)) (Den_apndr' hd.toDedupDefs _ _) (Den_bytes hd (n :: ns).dropLast b (by simp at h4 ⊢; omega))
      have bl := bytes_lt _ b
      have l := of_decide_eq_true l
      have room : bytes (n :: ns).dropLast * 256 ^ (5 - (n :: ns).length) + 256 ^ (5 - (n :: ns).length) ≤ 256 ^ 4 := by
        rw [← Nat.succ_mul]
        refine Nat.le_trans (Nat.mul_le_mul_right _ bl) ?_
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by simp at h1 h4 ⊢; omega)
      generalize 256 ^ (5 - (n :: ns).length) = w at *
      exact single hD (add_n hd.toDecDefs (mul_n hd.toDecDefs by_ sp (by omega)) la (by omega))
    · rw [ite_eq_right (by rw [h]; decide)]; exact const hD _ _

end

/-! ## Bits -/

/-- A number's last n bits, the greatest first. -/
def bits (n v : Nat) : List Nat := (List.range n).map fun i => v / 2 ^ (n - 1 - i) % 2

theorem bit_mod (v n k : Nat) (h : k < n) : v % 2 ^ n / 2 ^ k % 2 = v / 2 ^ k % 2 := by
  have t := Nat.testBit_mod_two_pow v n k
  rw [decide_eq_true h, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at t
  have t := decide_eq_decide.mp t
  omega

/-- The bits of a number are those of its front part and then those of what is left. -/
theorem bits_parts (m n v : Nat) : bits (m + n) v = bits m (v / 2 ^ n) ++ bits n (v % 2 ^ n) := by
  apply List.ext_getElem
  · simp [bits]
  · intro i h1 h2
    simp only [bits, List.length_map, List.length_range, List.length_append] at h1 h2
    by_cases h : i < m
    · rw [List.getElem_append_left (by simpa [bits] using h)]
      simp only [bits, List.getElem_map, List.getElem_range]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show n + (m - 1 - i) = m + n - 1 - i by omega]
    · rw [List.getElem_append_right (by simp [bits]; omega)]
      simp only [bits, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rw [bit_mod _ _ _ (by omega), show n - 1 - (i - m) = m + n - 1 - i by omega]

theorem bits_inj (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) : bits n a = bits n b ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have := congrArg (fun l : List Nat => l[n - 1 - i]?) h
      simp only [bits, List.getElem?_map, List.getElem?_range (show n - 1 - i < n by omega), Option.map_some] at this
      rw [show n - 1 - (n - 1 - i) = i by omega] at this
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Option.some.inj this]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro h; rw [h]

theorem bits_length (n v : Nat) : (bits n v).length = n := by simp [bits]

/-- **Two addresses have the same first bits exactly when they lie in the same block of that size.** -/
theorem bits_take (k n a b : Nat) (ha : a < 2 ^ (k + n)) (hb : b < 2 ^ (k + n)) : (bits (k + n) a).take k = (bits (k + n) b).take k ↔ a / 2 ^ n = b / 2 ^ n := by
  have t : ∀ v, (bits (k + n) v).take k = bits k (v / 2 ^ n) := fun v => by
    rw [bits_parts, List.take_append_of_le_length (by rw [bits_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [bits_length]; exact Nat.le_refl _)]
  rw [t, t]
  rw [Nat.pow_add, Nat.mul_comm] at ha hb
  exact bits_inj _ _ _ (Nat.div_lt_of_lt_mul ha) (Nat.div_lt_of_lt_mul hb)

section
variable {defs : Defs} {reg : Reg} (hd : AddressDefs defs)
include hd

omit hd in
/-- Bits, as lambda/base holds them. -/
def bv (l : List Nat) : V := .q (l.map fun b : Nat => V.n b).toArray

theorem Den_bits16 (v : Nat) (h : v < 2 ^ 62) : Den defs reg (.s "net:bits16") (.n v) = some (bv (bits 16 v)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.bits16]
  have di := Den_distl_v hd.toDedupDefs (reg := reg) (.n v) ((List.range 16).map fun i => V.n ((2 ^ (15 - i) : Nat) : Int))
  rw [List.map_map] at di
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) _ (fun i : Nat => V.q #[.n v, .n ((2 ^ (15 - i) : Nat) : Int)]) (fun i => V.n ((v / 2 ^ (16 - 1 - i) % 2 : Nat) : Int)) (List.range 16) fun i _ => by
    have p : 0 < 2 ^ (15 - i) := Nat.pow_pos (by decide)
    have q := Den_quotient hd.toDecDefs (reg := reg) v (2 ^ (15 - i)) h p
    have le := Nat.div_le_self v (2 ^ (15 - i))
    have s := sub_n (reg := reg) hd.toDecDefs (eId hd.base _) (mul_n hd.toDecDefs (num hd.toDecDefs _ 2) (div_n hd.toDecDefs (eId hd.base _) (num hd.toDecDefs (.n (v / 2 ^ (15 - i) : Nat)) 2) (by omega) (by decide)) (by omega)) (by omega) (by omega)
    rw [show v / 2 ^ (15 - i) - 2 * (v / 2 ^ (15 - i) / 2) = v / 2 ^ (16 - 1 - i) % 2 by rw [show 16 - 1 - i = 15 - i by omega]; omega] at s
    exact run2 hD q s
  refine run3 hD (both hD (eId hd.base _) (const hD _ _)) di al |>.trans ?_
  rw [bv, bits, List.map_map]; rfl

theorem Den_bits32 (v : Nat) (h : v < 2 ^ 32) : Den defs reg (.s "net:bits32") (.n v) = some (bv (bits 32 v)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.bits32]
  have i := eId (defs := defs) (reg := reg) hd.base (.n v)
  have q := div_n hd.toDecDefs i (num hd.toDecDefs _ 65536) (by omega) (by decide)
  have m := sub_n hd.toDecDefs i (mul_n hd.toDecDefs q (num hd.toDecDefs _ 65536) (by omega)) (by omega) (by omega)
  have a := run2 hD q (Den_bits16 hd (v / 65536) (by omega))
  have b := run2 hD m (Den_bits16 hd (v - v / 65536 * 65536) (by omega))
  refine (run2 hD (both hD a b) (Den_cat_v hd.toDedupDefs _ _)).trans ?_
  rw [← List.map_append, show v - v / 65536 * 65536 = v % 2 ^ 16 by omega, show 65536 = 2 ^ 16 from rfl, ← bits_parts 16 16 v]; rfl

omit hd in
/-- What stands before an address of 32 bits among those of 128: ::ffff:0:0/96. -/
def among4 : List Nat := List.replicate 80 0 ++ List.replicate 16 1

omit hd in
/-- **An address of 32 bits as one of 128**, and none as none. -/
def mapped : Option Nat → List Nat
  | none => []
  | some v => among4 ++ bits 32 v

theorem Den_mapped (v : Option Nat) (h : ∀ n, v = some n → n < 2 ^ 32) : Den defs reg (.s "net:mapped") (opt v) = some (bv (mapped v)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.mapped]
  cases v with
  | none => exact when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun h => by cases h
  | some v =>
    refine when hD false (Den_null_v hd.toDedupDefs [.n v]) (fun h => by cases h) fun _ => ?_
    refine (run2 hD (both hD (const hD _ _) (run2 hD (one _ []) (Den_bits32 hd v (h v rfl)))) (Den_cat_v hd.toDedupDefs (among4.map fun b : Nat => V.n b) _)).trans ?_
    rw [← List.map_append]; rfl

omit hd in
theorem joined_lt (ls : List (Option Nat)) (h1 : 1 ≤ ls.length) (h4 : ls.length ≤ 4) (n : Nat) (h : joined ls = some n) : n < 2 ^ 32 := by
  unfold joined at h
  simp only at h
  rw [show ls.length = (ls.map (·.getD 0)).length by simp] at h1 h4
  generalize ls.map (·.getD 0) = ns at *
  split at h
  · cases h
  · split at h
    · rename_i g
      obtain ⟨b, l⟩ := Bool.and_eq_true_iff.mp g
      have b : ∀ m ∈ ns.dropLast, m ≤ 255 := fun m hm => by have := List.all_eq_true.mp b m hm; simpa using this
      have bl := bytes_lt _ b
      have l := of_decide_eq_true l
      have room : bytes ns.dropLast * 256 ^ (5 - ns.length) + 256 ^ (5 - ns.length) ≤ 256 ^ 4 := by
        rw [← Nat.succ_mul]
        refine Nat.le_trans (Nat.mul_le_mul_right _ bl) ?_
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by simp; omega)
      have h := Option.some.inj h
      omega
    · cases h

omit hd in
theorem number_small (cs : List Char) (n : Nat) (h : number? cs = some n) : n < 2 ^ 62 := by
  unfold number? numbered at h
  split at h
  · cases h
  · split at h
    · rename_i g
      have := horner_bound _ (radix_small cs).1 _ fun d m => by have := List.all_eq_true.mp g d m; simp at this; exact this.2
      have h := Option.some.inj h
      omega
    · cases h

omit hd in
theorem octet_small (cs : List Char) (n : Nat) (h : octet? cs = some n) : n < 2 ^ 62 := by
  unfold octet? at h
  split at h
  · exact number_small cs n h
  · cases h

omit hd in
/-- Four numbers with points between, as an address of 128 bits. -/
def quad (cs : List Char) : List Nat := mapped (if (parts '.' cs).length = 4 then joined ((parts '.' cs).map octet?) else none)

theorem Den_quad (cs : List Char) : Den defs reg (.s "net:quad") (.s (String.ofList cs)) = some (bv (quad cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.quad]
  have pc := Theta.Den_pieces hd.cut (reg := reg) '.' (String.ofList cs)
  rw [String.toList_ofList] at pc
  unfold quad
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "net:octet") (fun p => V.s (String.ofList p)) (fun p => opt (octet? p)) (parts '.' cs) fun p _ => Den_octet hd p
  rw [show ((parts '.' cs).map fun p => opt (octet? p)) = ((parts '.' cs).map octet?).map opt by rw [List.map_map]; rfl] at al
  have len := Den_length_v hd.toDedupDefs (reg := reg) ((parts '.' cs).map fun p => V.s (String.ofList p))
  rw [List.length_map] at len
  have jl := joined_lt ((parts '.' cs).map octet?)
  have sm : ∀ l ∈ (parts '.' cs).map octet?, ∀ n, l = some n → n < 2 ^ 62 := fun l m n e => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp m; exact octet_small p n e
  have jn := Den_joined hd (reg := reg) ((parts '.' cs).map octet?)
  rw [List.length_map] at jl jn
  generalize hls : (parts '.' cs).map octet? = ls at *
  generalize (parts '.' cs) = ps at *
  have mid : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("length"), K(N(4)))), S(A("COMP"), A("net:joined"), S(A("ALPHA"), A("net:octet"))), K(S()))) (.q (ps.map fun p => V.s (String.ofList p)).toArray) = some (opt (if ps.length = 4 then joined ls else none)) := by
    refine when hD _ (eq_n hd.toDecDefs len (num hd.toDecDefs _ 4)) (fun h => ?_) fun h => ?_
    · have h := of_decide_eq_true h
      rw [ite_eq_left h]; exact run2 hD al (jn (by omega) (by omega) sm)
    · rw [ite_eq_right (of_decide_eq_false h)]; exact const hD _ _
  refine run3 hD (run2 hD (both hD (const hD (ch '.') _) (eId hd.base _)) pc) mid (Den_mapped hd _ fun n e => ?_)
  split at e
  · rename_i h; exact jl (by omega) (by omega) n e
  · cases e

omit hd in
/-- What stands between the points of a host; a point at its end says no more. -/
def labels (cs : List Char) : List (List Char) := if 1 < (parts '.' cs).length ∧ (parts '.' cs).getLast? = some [] then (parts '.' cs).dropLast else parts '.' cs

omit hd in
theorem labels_some (cs : List Char) : 1 ≤ (labels cs).length := by
  have := List.length_pos_iff.mpr (Theta.parts_some '.' cs)
  unfold labels
  split
  · simp; omega
  · exact this

theorem Den_labels (cs : List Char) : Den defs reg (.s "net:labels") (.s (String.ofList cs)) = some (.q ((labels cs).map fun p => V.s (String.ofList p)).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.labels]
  have pc := Theta.Den_pieces hd.cut (reg := reg) '.' (String.ofList cs)
  rw [String.toList_ofList] at pc
  refine run2 hD (run2 hD (both hD (const hD (ch '.') _) (eId hd.base _)) pc) ?_
  have ne := Theta.parts_some '.' cs
  unfold labels
  generalize parts '.' cs = ps at *
  cases ps with
  | nil => exact absurd rfl ne
  | cons p ps =>
    have len := Den_length_v hd.toDedupDefs (reg := reg) ((p :: ps).map fun p => V.s (String.ofList p))
    rw [List.length_map] at len
    have r := Den_1r hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
    rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)).getLast (by simp) = V.s (String.ofList ((p :: ps).getLast (by simp))) from
      List.getLast_map (f := fun p => V.s (String.ofList p)) (l := p :: ps) (by simp)] at r
    have q := run2 hD (both hD r (const hD (.s (String.ofList [])) _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [Texts.veq_text] at q
    have t := Texts.andThen hd.toTextDefs (gt_n hd.toDecDefs len (num hd.toDecDefs _ 1)) fun _ => q
    have e : (decide (1 < (p :: ps).length) && decide ((p :: ps).getLast (by simp) = [])) = decide (1 < (p :: ps).length ∧ (p :: ps).getLast? = some []) := by
      rw [List.getLast?_eq_some_getLast (by simp), Bool.eq_iff_iff]; simp
    rw [e] at t
    refine when hD _ t (fun h => ?_) fun h => ?_
    · rw [ite_eq_left (of_decide_eq_true h)]
      have := Den_tlr_v hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
      rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)) = (p :: ps).map fun p => V.s (String.ofList p) from rfl, ← List.map_dropLast] at this
      exact this
    · rw [ite_eq_right (of_decide_eq_false h)]; exact eId hd.base _

omit hd in
/-- **A host without colons as an address of 128 bits**, where it writes one: one to four numbers with points between. -/
def inet (cs : List Char) : List Nat := mapped (if (labels cs).length ≤ 4 then joined ((labels cs).map number?) else none)

theorem Den_inet (cs : List Char) : Den defs reg (.s "net:inet") (.s (String.ofList cs)) = some (bv (inet cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.inet]
  have lb := Den_labels hd (reg := reg) cs
  have h1 := labels_some cs
  unfold inet
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "net:number") (fun p => V.s (String.ofList p)) (fun p => opt (number? p)) (labels cs) fun p _ => Den_number hd p
  rw [show ((labels cs).map fun p => opt (number? p)) = ((labels cs).map number?).map opt by rw [List.map_map]; rfl] at al
  have len := Den_length_v hd.toDedupDefs (reg := reg) ((labels cs).map fun p => V.s (String.ofList p))
  rw [List.length_map] at len
  have jl := joined_lt ((labels cs).map number?)
  have sm : ∀ l ∈ (labels cs).map number?, ∀ n, l = some n → n < 2 ^ 62 := fun l m n e => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp m; exact number_small p n e
  have jn := Den_joined hd (reg := reg) ((labels cs).map number?)
  rw [List.length_map] at jl jn
  generalize hls : (labels cs).map number? = ls at *
  generalize (labels cs) = ps at *
  have mid : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), A("length"), K(N(4)))), S(A("COMP"), A("net:joined"), S(A("ALPHA"), A("net:number"))), K(S())))
      (.q (ps.map fun p => V.s (String.ofList p)).toArray) = some (opt (if ps.length ≤ 4 then joined ls else none)) := by
    refine when hD _ (le_n hd.toDecDefs len (num hd.toDecDefs _ 4)) (fun h => ?_) fun h => ?_
    · have h := of_decide_eq_true h
      rw [ite_eq_left h]; exact run2 hD al (jn h1 h sm)
    · rw [ite_eq_right (of_decide_eq_false h)]; exact const hD _ _
  refine run3 hD lb mid (Den_mapped hd _ fun n e => ?_)
  split at e
  · rename_i h; exact jl h1 h n e
  · cases e

end
end Core.Addresses
