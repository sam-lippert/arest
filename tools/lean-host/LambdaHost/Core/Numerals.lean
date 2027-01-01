import LambdaHost.Core.Compare
import LambdaHost.Core.Lookups
import LambdaHost.Core.TextPieces
import LambdaHost.Core.DecimalQuotients
/-
NUMBERS AS TEXTS. Which texts spell a number, as read:kind_isint and read:kind_isdec decide it, and which number each spells
(Den_isint, Den_number, Den_isdec, Den_parse); how a decimal is written (Den_text); and that what is written is read back as
the same decimal (whole_back, decimal_back). A whole number is one that 64 bits hold, and a plain decimal has eighteen digits
or fewer.
-/
namespace Core.Numerals
DEFS_OF("../../../../lambda/base", "theta:aton", "json:scalar");
open Mu Algebra
open Core.Decimals (trim Den_times run2 run3 run4 both three const when one two third nth)
open Core.Join (digitVal digitsVal signSplit)
open Core.Compare (digitVal_lt foldl_digits digitsVal_lt digitsVal_append isDigit_cases)

structure NumDefs (defs : Defs) : Prop extends Core.Decimals.DecDefs defs where
  onBase : OnBase defs
  and_all : defs["fp:and_all"]? = some L.«fp:and_all»
  dval : defs["read:kind_dval"]? = some L.«read:kind_dval»
  int : defs["read:kind_int"]? = some L.«read:kind_int»
  neg : defs["read:kind_neg"]? = some L.«read:kind_neg»
  number : defs["read:kind_number"]? = some L.«read:kind_number»
  signed : defs["read:kind_signed"]? = some L.«read:kind_signed»
  fits19 : defs["read:kind_fits19"]? = some L.«read:kind_fits19»
  whole : defs["read:kind_isint"]? = some L.«read:kind_isint»
  isdigits : defs["read:rule_isdigits"]? = some L.«read:rule_isdigits»
  isdigit : defs["charisdigit"]? = some L.«charisdigit»
  firstn : defs["read:firstn"]? = some L.«read:firstn»
  dropn : defs["read:dropn"]? = some L.«read:dropn»
  unplus : defs["value:unplus"]? = some L.«value:unplus»
  tail : defs["text:tail"]? = some L.«text:tail»
  alldigits : defs["net:alldigits"]? = some L.«net:alldigits»
  pos1 : defs["read:pos1"]? = some L.«read:pos1»
  idx : defs["read:rule_idx"]? = some L.«read:rule_idx»
  isdec : defs["read:kind_isdec"]? = some L.«read:kind_isdec»
  msof : defs["dec:ms_of"]? = some L.«dec:ms_of»
  negms : defs["dec:neg_ms"]? = some L.«dec:neg_ms»
  parse : defs["dec:parse"]? = some L.«dec:parse»
  pad : defs["dec:pad"]? = some L.«dec:pad»
  frac : defs["dec:utext_frac"]? = some L.«dec:utext_frac»
  text : defs["dec:text"]? = some L.«dec:text»
  mantlex : defs["value:is_mantlex"]? = some L.«value:is_mantlex»
  declex : defs["value:is_declex"]? = some L.«value:is_declex»
  explex : defs["value:is_explex"]? = some L.«value:is_explex»
  parts : defs["value:exp_parts"]? = some L.«value:exp_parts»
  fits : defs["value:exp_fits"]? = some L.«value:exp_fits»
  shift : defs["dec:shift"]? = some L.«dec:shift»
  parseexp : defs["dec:parse_exp"]? = some L.«dec:parse_exp»
  declexed : defs["value:dec_lex"]? = some L.«value:dec_lex»
  lexof : defs["value:lexof"]? = some L.«value:lexof»
  asdec : defs["value:as_dec"]? = some L.«value:as_dec»
  shown : defs["value:text"]? = some L.«value:text»
  or2 : defs["fp:or2"]? = some L.«fp:or2»
  numbers : defs["value:numbers"]? = some L.«value:numbers»
  vplus : defs["value:plus"]? = some L.«value:plus»
  vminus : defs["value:minus"]? = some L.«value:minus»
  vtimes : defs["value:times"]? = some L.«value:times»
  vover : defs["value:over"]? = some L.«value:over»
  vrounded : defs["value:rounded"]? = some L.«value:rounded»

/-- A character, as chars gives it. -/
abbrev ch (c : Char) : V := .s (String.singleton c)

/-- A list of characters, as chars gives them. -/
abbrev chs (cs : List Char) : V := .q (cs.map ch).toArray

section
variable {defs : Defs} {reg : Reg} (hd : NumDefs defs)
include hd

theorem Den_ge_s (a b : String) : Den defs reg (.s "ge") (.q #[.s a, .s b]) = some (Mu.tv (compare a b != .lt)) := by
  rw [eP hd.ge (by decide)]; simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]
theorem Den_le_s (a b : String) : Den defs reg (.s "le") (.q #[.s a, .s b]) = some (Mu.tv (compare a b != .gt)) := by
  rw [eP hd.le (by decide)]; simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]
theorem Den_lt_s (a b : String) : Den defs reg (.s "lt") (.q #[.s a, .s b]) = some (Mu.tv (compare a b == .lt)) := by
  rw [Den_def defs reg hd.lt, lt_body]
  have := run2 hd.toDecDefs (Den_ge_s hd (reg := reg) a b) (Den_not_v hd.toDedupDefs _)
  rw [this]; cases compare a b <;> rfl

theorem Den_dval (c : Char) (h : c.isDigit = true) : Den defs reg (.s "read:kind_dval") (ch c) = some (.n (digitVal c : Nat)) := by
  rw [Den_def defs reg hd.dval]
  have L := fun (k : String) => run2 hd.toDecDefs (both hd.toDecDefs (eId hd.base (ch c)) (const hd.toDecDefs (reg := reg) (.s k) _)) (Den_lt_s hd _ _)
  have Q := fun (k : String) => run2 hd.toDecDefs (both hd.toDecDefs (eId hd.base (ch c)) (const hd.toDecDefs (reg := reg) (.s k) _)) (Den_eq_v hd.toDedupDefs _ _)
  have K := fun (v : V) => const hd.toDecDefs (reg := reg) v (ch c)
  rcases isDigit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  repeat first
    | exact K _
    | refine when hd.toDecDefs true (L _) (fun _ => ?_) (fun b => absurd b (by decide))
    | refine when hd.toDecDefs false (L _) (fun b => absurd b (by decide)) (fun _ => ?_)
    | refine when hd.toDecDefs true (Q _) (fun _ => ?_) (fun b => absurd b (by decide))
    | refine when hd.toDecDefs false (Q _) (fun b => absurd b (by decide)) (fun _ => ?_)

omit hd in
/-- A number of digits is no less than what is read of it so far. -/
theorem fold_ge (cs : List Char) (n : Nat) : n ≤ cs.foldl (fun n c => n * 10 + digitVal c) n := by
  rw [foldl_digits]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) (Nat.le_add_right _ _)

theorem Den_tail (c : Char) (cs : List Char) : Den defs reg (.s "tl") (chs (c :: cs)) = some (chs cs) := Den_tl_v hd.toDedupDefs _ _

theorem Den_more (n : Int) (cs : List Char) (f : V) (hf : Den defs reg f (.q #[.n n, chs cs]) = some (Mu.tv cs.isEmpty)) :
    Den defs reg (.q #[.s "COMP", .s "not", f]) (.q #[.n n, chs cs]) = some (Mu.tv !cs.isEmpty) := run2 hd.toDecDefs hf (Den_not_v hd.toDedupDefs _)

theorem Den_none (n : Int) (cs : List Char) : Den defs reg (.q #[.s "COMP", .s "null", .n 2]) (.q #[.n n, chs cs]) = some (Mu.tv cs.isEmpty) := by
  have := run2 hd.toDecDefs (two (reg := reg) (.n n) (chs cs) []) (Den_null_v hd.toDedupDefs (cs.map ch))
  rwa [List.isEmpty_map] at this

/-- read:kind_int: the number that digits spell, where 64 bits hold it. -/
theorem Den_int (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) (hm : digitsVal cs < 2 ^ 63) :
    Den defs reg (.s "read:kind_int") (chs cs) = some (.n (digitsVal cs : Nat)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.int]
  refine run3 hD (both hD (const hD _ _) (eId hd.base _)) ?_ (one _ [chs []])
  suffices ∀ (cs : List Char) (n : Nat), (∀ c ∈ cs, c.isDigit = true) → cs.foldl (fun n c => n * 10 + digitVal c) n < 2 ^ 63 →
      Den defs reg _ (.q #[.n n, chs cs]) = some (.q #[.n (cs.foldl (fun n c => n * 10 + digitVal c) n : Nat), chs []]) from this cs 0 h hm
  intro cs
  induction cs with
  | nil => intro n _ _; exact W_stop hd.while_ (b := Mu.tv false) (Den_more hd _ [] _ (Den_none hd _ [])) rfl
  | cons c cs ih =>
    intro n h hb
    have hc := digitVal_lt (h c (by simp))
    have hg := fold_ge cs (n * 10 + digitVal c)
    rw [List.foldl_cons] at hb ⊢
    refine (W_step hd.while_ (b := Mu.tv true) (Den_more hd _ (c :: cs) _ (Den_none hd _ _)) rfl ?_).trans (ih _ (fun x hx => h x (by simp [hx])) hb)
    have t1 := Den_times hD (reg := reg) n 10 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have p1 := Den_plus hd.toDedupDefs (reg := reg) ((n : Int) * 10) (digitVal c : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have s2 := two (defs := defs) (reg := reg) (.n (n : Int)) (chs (c :: cs)) []
    have d1 := run2 hD (run2 hD s2 (one (reg := reg) (ch c) (cs.map ch))) (Den_dval hd c (h c (by simp)))
    exact both hD (run2 hD (both hD (run2 hD (both hD (one _ [_]) (const hD _ _)) t1) d1) (by simpa using p1)) (run2 hD s2 (Den_tail hd c cs))

omit hd in
theorem Den_first (c : Char) (cs : List Char) : Den defs reg (.n 1) (chs (c :: cs)) = some (ch c) := one _ _

theorem Den_chs (t : String) : Den defs reg (.s "chars") (.s t) = some (chs t.toList) := Den_chars hd.toDedupDefs t

/-- read:kind_neg: the number that digits spell after a minus, where 64 bits hold it. -/
theorem Den_neg (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) (hm : digitsVal cs ≤ 2 ^ 63) :
    Den defs reg (.s "read:kind_neg") (chs cs) = some (.n (-(digitsVal cs : Nat))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.neg]
  refine run3 hD (both hD (const hD _ _) (eId hd.base _)) ?_ (one _ [chs []])
  suffices ∀ (cs : List Char) (n : Nat), (∀ c ∈ cs, c.isDigit = true) → cs.foldl (fun n c => n * 10 + digitVal c) n ≤ 2 ^ 63 →
      Den defs reg _ (.q #[.n (-(n : Int)), chs cs]) = some (.q #[.n (-(cs.foldl (fun n c => n * 10 + digitVal c) n : Nat)), chs []]) from this cs 0 h hm
  have test : ∀ (n : Int) (cs : List Char), Den defs reg (.q #[.s "COMP", .s "not", .s "null", .n 2]) (.q #[.n n, chs cs]) = some (Mu.tv !cs.isEmpty) := fun n cs => by
    have := run3 hD (two (reg := reg) (.n n) (chs cs) []) (Den_null_v hd.toDedupDefs (cs.map ch)) (Den_not_v hd.toDedupDefs _)
    rwa [List.isEmpty_map] at this
  intro cs
  induction cs with
  | nil => intro n _ _; exact W_stop hd.while_ (b := Mu.tv false) (test _ []) rfl
  | cons c cs ih =>
    intro n h hb
    have hc := digitVal_lt (h c (by simp))
    have hg := fold_ge cs (n * 10 + digitVal c)
    rw [List.foldl_cons] at hb ⊢
    refine (W_step hd.while_ (b := Mu.tv true) (test _ (c :: cs)) rfl ?_).trans (ih _ (fun x hx => h x (by simp [hx])) hb)
    have t1 := Den_times hD (reg := reg) (-(n : Int)) 10 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have p1 := Den_minus hd.toDedupDefs (reg := reg) (-(n : Int) * 10) (digitVal c : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show -(n : Int) * 10 - (digitVal c : Nat) = -((n * 10 + digitVal c : Nat) : Int) by omega] at p1
    have s2 := two (defs := defs) (reg := reg) (.n (-(n : Int))) (chs (c :: cs)) []
    have d1 := run3 hD s2 (Den_first c cs) (Den_dval hd c (h c (by simp)))
    exact both hD (run2 hD (both hD (run2 hD (both hD (one _ [_]) (const hD _ _)) t1) d1) p1) (run2 hD s2 (Den_tail hd c cs))

omit hd in
theorem lt_single (a b : Char) : String.singleton a < String.singleton b ↔ a < b := by
  rw [← String.toList_lt_toList_iff]; simp [List.cons_lt_cons_iff]

omit hd in
theorem le_single (a b : Char) : (compare (String.singleton a) (String.singleton b) != .gt) = decide (a ≤ b) := by
  rw [Core.DS.cmp_le, decide_eq_decide, ← Std.not_lt, lt_single, Char.not_lt]

omit hd in
theorem ge_single (a b : Char) : (compare (String.singleton a) (String.singleton b) != .lt) = decide (b ≤ a) := by
  rw [← le_single, Std.OrientedCmp.eq_swap (cmp := compare) (a := String.singleton a)]
  cases compare (String.singleton b) (String.singleton a) <;> rfl

omit hd in
theorem digit_by (c : Char) : (decide ('0' ≤ c) && decide (c ≤ '9')) = c.isDigit := by
  simp [Char.isDigit, Char.le_def]

/-- charisdigit, of one character. -/
theorem Den_isdigit (c : Char) : Den defs reg (.s "charisdigit") (ch c) = some (Mu.tv c.isDigit) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.isdigit]
  have hc := Den_chs hd (reg := reg) (String.singleton c)
  rw [show (String.singleton c).toList = [c] by simp] at hc
  have h1 := run2 hD hc (Den_first c [])
  refine when hD false (run2 hD hc (Den_null_v hd.toDedupDefs [ch c])) (fun b => absurd b (by decide)) fun _ => ?_
  have hge := run2 hD (both hD h1 (const hD (.s "0") _)) (Den_ge_s hd _ _)
  have hle := run2 hD (both hD h1 (const hD (.s "9") _)) (Den_le_s hd _ _)
  rw [show ("0" : String) = String.singleton '0' from rfl, ge_single] at hge
  rw [show ("9" : String) = String.singleton '9' from rfl, le_single] at hle
  have := run2 hD (both hD hge hle) (Den_and_v hd.toDedupDefs _ _)
  rwa [digit_by] at this

/-- read:rule_isdigits: whether each of some characters is a digit. -/
theorem Den_isdigits (cs : List Char) : Den defs reg (.s "read:rule_isdigits") (chs cs) = some (Mu.tv (cs.all Char.isDigit)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.isdigits]
  have each := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "charisdigit") ch (fun c : Char => Mu.tv c.isDigit) cs fun c _ => Den_isdigit hd c
  have all := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) (cs.map Char.isDigit)
  rw [List.map_map] at all
  have := run2 hD (run2 hD (eId hd.base _) each) all
  rwa [List.all_map] at this

/-- read:kind_signed: the characters after a minus, and whether there is one. -/
theorem Den_signed (t : String) : Den defs reg (.s "read:kind_signed") (.s t) =
    some (.q #[chs (signSplit t.toList).2, Mu.tv (signSplit t.toList).1]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.signed]
  refine run2 hD (Den_chs hd t) ?_
  cases t.toList with
  | nil => exact when hD true (Den_null_v hd.toDedupDefs []) (fun _ => both hD (eId hd.base _) (const hD _ _)) fun b => absurd b (by decide)
  | cons c cs =>
    refine when hD false (Den_null_v hd.toDedupDefs _) (fun b => absurd b (by decide)) fun _ => ?_
    have q := run2 hD (both hD (Den_first (reg := reg) c cs) (const hD (.s "-") _)) (Den_eq_v hd.toDedupDefs _ _)
    have hv : veq (ch c) (.s "-") = true ↔ c = '-' := by
      rw [veq_iff]
      exact ⟨fun h => by injection h with h; simpa using congrArg String.toList h, fun h => by rw [h]; rfl⟩
    refine when hD _ q (fun b => ?_) fun b => ?_
    · rw [hv.mp b]; exact both hD (Den_tail hd _ _) (const hD _ _)
    · have h : ¬ c = '-' := fun z => by rw [hv.mpr z] at b; exact absurd b (by decide)
      have e : signSplit (c :: cs) = (false, c :: cs) := by simp [signSplit, h]
      rw [e]; exact both hD (eId hd.base _) (const hD _ _)

/-- read:firstn and read:dropn cut a list. -/
theorem Den_firstn (l : List V) (k : Nat) (hl : l.length < 2 ^ 63 - 1) :
    Den defs reg (.s "read:firstn") (.q #[.n k, .q l.toArray]) = some (.q (l.take k).toArray) := by
  rw [Den_def defs reg hd.firstn]
  exact run2 hd.toDecDefs (both hd.toDecDefs (two _ _ []) (one _ [_])) (Den_take hd.onBase l k hl)

theorem Den_dropn : ∀ (k : Nat) (l : List V), k ≤ l.length → k < 2 ^ 62 →
    Den defs reg (.s "read:dropn") (.q #[.n k, .q l.toArray]) = some (.q (l.drop k).toArray) := by
  have hD := hd.toDecDefs
  intro k l hk hb
  rw [Den_def defs reg hd.dropn]
  refine run2 hD ?_ (two (.n 0) (.q (l.drop k).toArray) [])
  have test : ∀ (j : Nat) (l : List V), Den defs reg (lam% S(A("COMP"), A("gt"), S(A("CONS"), N(1), K(N(0))))) (.q #[.n j, .q l.toArray]) =
      some (Mu.tv (decide ((0 : Int) < j))) := fun j l => run2 hD (both hD (one _ [_]) (const hD _ _)) (Decimals.Den_gt_i hD _ _)
  induction k generalizing l with
  | zero => exact W_stop hd.while_ (b := Mu.tv false) (test 0 l) rfl
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons x l =>
      have p := Den_plus hd.toDedupDefs (reg := reg) (k + 1 : Nat) (-1) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show ((k + 1 : Nat) : Int) + -1 = (k : Nat) by omega] at p
      refine (W_step hd.while_ (b := Mu.tv true) (by rw [test, decide_eq_true (by omega)]) rfl ?_).trans (ih l (by simpa using hk) (by omega))
      exact both hD (run2 hD (both hD (one _ [_]) (const hD _ _)) p) (run2 hD (two _ _ []) (Den_tl_v hd.toDedupDefs x l))

/-- read:kind_fits19: of nineteen digits, whether 64 bits hold their number, or after a minus its negative. -/
theorem Den_fits19 (ds : List Char) (g : Bool) (h : ∀ c ∈ ds, c.isDigit = true) (hl : ds.length = 19) :
    Den defs reg (.s "read:kind_fits19") (.q #[chs ds, Mu.tv g]) = some (Mu.tv (decide (digitsVal ds ≤ if g then 2 ^ 63 else 2 ^ 63 - 1))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.fits19]
  have e : ds = ds.take 18 ++ [ds[18]] := by
    have := List.take_append_getElem (l := ds) (i := 18) (by omega)
    rw [this, List.take_of_length_le (by omega)]
  have h1 : ∀ c ∈ ds.take 18, c.isDigit = true := fun c hc => h c (List.mem_of_mem_take hc)
  have h2 : ds[18].isDigit = true := h _ (List.getElem_mem _)
  have v1 := digitsVal_lt (ds.take 18) h1
  rw [List.length_take, hl, show min 18 19 = 18 from rfl] at v1
  have v2 := digitVal_lt h2
  have val : digitsVal ds = digitsVal (ds.take 18) * 10 + digitVal ds[18] := by
    conv => lhs; rw [e]
    rw [digitsVal_append]; simp [digitsVal]
  have f := run2 hD (both hD (const hD (.n 18) _) (one (chs ds) [Mu.tv g])) (Den_firstn hd (reg := reg) (ds.map ch) 18 (by simp only [List.length_map]; omega))
  rw [← List.map_take] at f
  have a := run2 hD f (Den_int hd _ h1 (by omega))
  have s := nth (defs := defs) (reg := reg) (ds.map ch) 18 (by simp only [List.length_map]; omega)
  rw [List.getElem_map] at s
  have b := run3 hD (one (reg := reg) (chs ds) [Mu.tv g]) s (Den_dval hd _ h2)
  have c : Den defs reg (lam% S(A("COND"), N(2), K(N(8)), K(N(7)))) (.q #[chs ds, Mu.tv g]) = some (.n (if g then 8 else 7)) :=
    when hD g (two _ _ []) (fun b => by rw [b]; exact const hD _ _) fun b => by rw [b]; exact const hD _ _
  rw [val]
  generalize digitsVal (ds.take 18) = p at *
  generalize digitVal ds[18] = q at *
  refine run2 hD (three hD a b c) ?_
  refine when hD (decide ((p : Int) < 922337203685477580)) (run2 hD (both hD (one _ [_, _]) (const hD _ _)) (Den_lt_n hd.toDedupDefs _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [decide_eq_true (by split <;> omega)]; exact const hD _ _
  · have b := of_decide_eq_false b
    have hv : veq (.n (p : Int)) (.n 922337203685477580) = decide (p = 922337203685477580) := by
      rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
      exact ⟨fun h => by have := V.n.inj h; omega, fun h => congrArg V.n (by omega)⟩
    have hq := run2 hD (both hD (one (reg := reg) (.n (p : Int)) [.n (q : Int), .n (if g then 8 else 7)]) (const hD (.n 922337203685477580) _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [hv] at hq
    refine when hD _ hq (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      have := run2 hD (both hD (two (reg := reg) (.n (p : Int)) (.n (q : Int)) [.n (if g then 8 else 7)]) (third (.n (p : Int)) (.n (q : Int)) (.n (if g then 8 else 7)) [])) (Den_le_n hd.toDedupDefs _ _)
      rw [this]
      refine congrArg (fun z => some (Mu.tv z)) (decide_eq_decide.mpr ?_)
      cases g
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true]; omega
    · have c := of_decide_eq_false c
      rw [decide_eq_false (by split <;> omega)]; exact const hD _ _

omit hd in
/-- A text that spells a whole number 64 bits hold: a run of at most nineteen digits, a minus before it or not. -/
def whole (t : String) : Bool :=
  let (g, ds) := signSplit t.toList
  !ds.isEmpty && decide (ds.length ≤ 19) && ds.all Char.isDigit && decide (digitsVal ds ≤ if g then 2 ^ 63 else 2 ^ 63 - 1)

/-- The number that it spells. -/
def number (t : String) : Int :=
  let (g, ds) := signSplit t.toList
  if g then -(digitsVal ds : Nat) else digitsVal ds

/-- read:kind_isint: whether a text spells a whole number that 64 bits hold. -/
theorem Den_isint (t : String) : Den defs reg (.s "read:kind_isint") (.s t) = some (Mu.tv (whole t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.whole]
  refine run2 hD (Den_signed hd t) ?_
  show _ = some (Mu.tv (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
    decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)))
  generalize (signSplit t.toList).1 = g
  generalize (signSplit t.toList).2 = ds
  have len := run2 hD (one (reg := reg) (chs ds) [Mu.tv g]) (Den_length_v hd.toDedupDefs (ds.map ch))
  rw [List.length_map] at len
  have nul := run2 hD (one (reg := reg) (chs ds) [Mu.tv g]) (Den_null_v hd.toDedupDefs (ds.map ch))
  rw [List.isEmpty_map] at nul
  refine when hD _ nul (fun b => ?_) fun b => ?_
  · rw [b]; simp only [Bool.not_true, Bool.false_and]; exact const hD _ _
  rw [b]; simp only [Bool.not_false, Bool.true_and]
  refine when hD (decide ((19 : Int) < ds.length)) (run2 hD (both hD len (const hD _ _)) (Decimals.Den_gt_i hD _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [decide_eq_false (by omega), Bool.false_and, Bool.false_and]; exact const hD _ _
  have b := of_decide_eq_false b
  rw [decide_eq_true (by omega), Bool.true_and]
  refine when hD _ (run2 hD (one _ [_]) (Den_isdigits hd ds)) (fun c => ?_) fun c => ?_
  · rw [c, Bool.true_and]
    have hc : ∀ c ∈ ds, c.isDigit = true := List.all_eq_true.mp c
    refine when hD (decide ((ds.length : Int) < 19)) (run2 hD (both hD len (const hD _ _)) (Den_lt_n hd.toDedupDefs _ _)) (fun d => ?_) fun d => ?_
    · have d := of_decide_eq_true d
      have v := Nat.lt_of_lt_of_le (digitsVal_lt ds hc) (Nat.pow_le_pow_right (n := 10) (by omega) (show ds.length ≤ 18 by omega))
      rw [decide_eq_true (by split <;> omega)]; exact const hD _ _
    · have d := of_decide_eq_false d
      exact Den_fits19 hd ds g hc (by omega)
  · rw [c, Bool.false_and]; exact const hD _ _

/-- read:kind_number: the number that such a text spells. -/
theorem Den_number (t : String) (h : whole t = true) : Den defs reg (.s "read:kind_number") (.s t) = some (.n (number t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.number]
  refine run2 hD (Den_signed hd t) ?_
  show _ = some (V.n (if (signSplit t.toList).1 then -(digitsVal (signSplit t.toList).2 : Nat) else digitsVal (signSplit t.toList).2))
  have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
    decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
  generalize (signSplit t.toList).1 = g at *
  generalize (signSplit t.toList).2 = ds at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  refine when hD g (two _ _ []) (fun b => ?_) fun b => ?_
  · subst b; exact run2 hD (one _ [_]) (Den_neg hd ds h1 h2)
  · subst b; exact run2 hD (one _ [_]) (Den_int hd ds h1 (by simp at h2; omega))

/-- json:scalar: a word as the number it spells, and any other as itself. -/
theorem Den_scalar (hs : defs["json:scalar"]? = some L.«json:scalar») (t : String) : Den defs reg (.s "json:scalar") (.s t) = some (if whole t then .n (number t) else .s t) := by
  rw [Den_def defs reg hs]
  refine when hd.toDecDefs _ (Den_isint hd t) (fun b => ?_) fun b => ?_
  · rw [b]; exact Den_number hd t b
  · rw [b]; exact eId hd.base _

/-- Characters put together to a text. -/
theorem Den_joined (cs : List Char) : Den defs reg (.s "implode") (.q #[.s "", chs cs]) = some (.s (String.ofList cs)) := by
  have := Theta.Den_implode_run hd.toDedupDefs (reg := reg) cs
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some] at this
  exact this

/-- text:tail: a text without its first character. -/
theorem Den_texttail (t : String) (c : Char) (cs : List Char) (h : t.toList = c :: cs) :
    Den defs reg (.s "text:tail") (.s t) = some (.s (String.ofList cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.tail]
  have a := run2 hD (Den_chs hd (reg := reg) t) (h ▸ Den_tail hd c cs)
  exact run2 hD (both hD (const hD (.s "") _) a) (Den_joined hd cs)

/-- net:alldigits: whether a text has characters and each is a digit. -/
theorem Den_alldigits (t : String) : Den defs reg (.s "net:alldigits") (.s t) = some (Mu.tv (!t.toList.isEmpty && t.toList.all Char.isDigit)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.alldigits]
  have n := run2 hD (Den_chs hd (reg := reg) t) (Den_null_v hd.toDedupDefs (t.toList.map ch))
  rw [List.isEmpty_map] at n
  refine when hD _ n (fun b => ?_) fun b => ?_
  · rw [b]; exact const hD _ _
  · rw [b]; exact run2 hD (Den_chs hd t) (Den_isdigits hd _)

omit hd in
/-- A text without the plus sign before a whole number. -/
def unplus (t : String) : String :=
  match t.toList with
  | '+' :: cs => if !cs.isEmpty && cs.all Char.isDigit then String.ofList cs else t
  | _ => t

omit hd in
theorem veq_ch (c d : Char) : veq (ch c) (.s (String.singleton d)) = decide (c = d) := by
  rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
  exact ⟨fun h => by have := V.s.inj h; simpa using congrArg String.toList this, fun h => by rw [h]⟩

/-- value:unplus. -/
theorem Den_unplus (t : String) : Den defs reg (.s "value:unplus") (.s t) = some (.s (unplus t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unplus]
  have hc := Den_chs hd (reg := reg) t
  unfold unplus
  cases h : t.toList with
  | nil =>
    rw [h] at hc
    refine when hD false ?_ (fun b => absurd b (by decide)) fun _ => eId hd.base _
    exact when hD true (run2 hD hc (Den_null_v hd.toDedupDefs [])) (fun _ => const hD _ _) fun b => absurd b (by decide)
  | cons c cs =>
    rw [h] at hc
    have q := run2 hD (both hD (run2 hD hc (Den_first (reg := reg) c cs)) (const hD (.s "+") _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [show ("+" : String) = String.singleton '+' from rfl, veq_ch] at q
    refine when hD (decide (c = '+')) (when hD false (run2 hD hc (Den_null_v hd.toDedupDefs _)) (fun b => absurd b (by decide)) fun _ => q) (fun b => ?_) fun b => ?_
    · have b := of_decide_eq_true b
      subst b
      have tl := Den_texttail hd (reg := reg) t _ cs h
      have al := run2 hD tl (Den_alldigits hd _)
      rw [String.toList_ofList] at al
      refine when hD _ al (fun b => ?_) fun b => ?_
      · simp only [b, ite_true]; exact tl
      · simp only [b, Bool.false_eq_true, ite_false]; exact eId hd.base _
    · have b := of_decide_eq_false b
      rw [eId hd.base]
      split
      · next z => exact absurd (List.cons.inj z).1 b
      · rfl

/-- theta:aton: a text as the whole number that it spells, a plus sign before it or not, and any other as itself. -/
theorem Den_aton (ha : defs["theta:aton"]? = some L.«theta:aton») (t : String) : Den defs reg (.s "theta:aton") (.s t) =
    some (if whole (unplus t) then .n (number (unplus t)) else .s t) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg ha]
  refine when hD _ (run2 hD (Den_unplus hd t) (Den_isint hd _)) (fun b => ?_) fun b => ?_
  · rw [b]; exact run2 hD (Den_unplus hd t) (Den_number hd _ b)
  · rw [b]; exact eId hd.base _

omit hd in
/-- The place of a character, counted from 1, and 0 where it is none of them. -/
def place (c : Char) (cs : List Char) : Nat := if c ∈ cs then cs.idxOf c + 1 else 0

omit hd in
theorem places (c : Char) : ∀ (cs : List Char) (k : Nat),
    (((cs.zip (List.range' k cs.length)).map fun p => if p.1 = c then [V.n p.2] else []).flatten).head? =
      if c ∈ cs then some (V.n (cs.idxOf c + k : Nat)) else none
  | [], _ => by simp
  | x :: cs, k => by
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, List.flatten_cons]
    by_cases h : x = c
    · subst h; simp
    · have h' : ¬ c = x := fun z => h z.symm
      have i : (x :: cs).idxOf c = cs.idxOf c + 1 := by rw [List.idxOf_cons]; simp [h]
      rw [ite_eq_right h, List.nil_append, places c cs (k + 1), i]
      simp only [List.mem_cons, h', false_or]
      split
      · congr 3; omega
      · rfl

/-- read:rule_idx: the first place of a character among some. -/
theorem Den_idx (c : Char) (cs : List Char) (hl : cs.length < 2 ^ 63 - 1) :
    Den defs reg (.s "read:rule_idx") (.q #[ch c, chs cs]) = some (.n (place c cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.idx]
  have s1 := one (defs := defs) (reg := reg) (ch c) [chs cs]
  have s2 := two (defs := defs) (reg := reg) (ch c) (chs cs) []
  have found : Den defs reg (.s "read:pos1") (.q #[ch c, chs cs]) =
      some (.q ((cs.zip (List.range' 1 cs.length)).map fun p => if p.1 = c then [V.n p.2] else []).flatten.toArray) := by
    rw [Den_def defs reg hd.pos1]
    have n := run2 hD s2 (Den_null_v hd.toDedupDefs (cs.map ch))
    rw [List.isEmpty_map] at n
    refine when hD _ n (fun b => ?_) fun b => ?_
    · rw [List.isEmpty_iff.mp b]; exact const hD _ _
    have ln := run2 hD s2 (Den_length_v hd.toDedupDefs (cs.map ch))
    rw [List.length_map] at ln
    have io := run2 hD ln (Den_iota hd.toDedupDefs cs.length hl)
    have tr := run2 hD (both hD s2 io) (Den_trans2 hd.toDedupDefs (cs.map ch) (nums 1 cs.length) (by simp [nums]))
    have z : (cs.map ch).zip (nums 1 cs.length) = (cs.zip (List.range' 1 cs.length)).map fun p => (ch p.1, V.n (p.2 : Nat)) := by
      rw [List.range'_eq_map_range, nums, List.zip_map, List.zip_map_right, List.map_map]; rfl
    rw [z, List.map_map] at tr
    have al := Theta.Den_each hd.toBaseDefs (reg := reg)
      (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(2)))), S(A("CONS"), S(A("COMP"), N(2), N(2))), K(PHI())))
      (fun p : Char × Nat => V.q #[ch c, .q #[ch p.1, .n (p.2 : Nat)]]) (fun p => V.q (if p.1 = c then [V.n p.2] else []).toArray)
      (cs.zip (List.range' 1 cs.length)) fun p _ => by
        have t2 := two (defs := defs) (reg := reg) (ch c) (.q #[ch p.1, .n (p.2 : Nat)]) []
        have q := run2 hD (both hD (one (reg := reg) (ch c) [.q #[ch p.1, .n (p.2 : Nat)]]) (run2 hD t2 (one _ [_]))) (Den_eq_v hd.toDedupDefs _ _)
        rw [show ch p.1 = .s (String.singleton p.1) from rfl, veq_ch] at q
        refine when hD _ q (fun b => ?_) fun b => ?_
        · rw [ite_eq_left (of_decide_eq_true b).symm]; exact Decimals.single hD (run2 hD t2 (two _ _ []))
        · rw [ite_eq_right fun z => of_decide_eq_false b z.symm]; exact const hD _ _
    have fl := Den_flatten hd.toBaseDefs (reg := reg) ((cs.zip (List.range' 1 cs.length)).map fun p => if p.1 = c then [V.n p.2] else [])
    rw [List.map_map] at fl
    exact run3 hD (run2 hD (both hD s1 tr) (Den_distl_v hd.toDedupDefs _ _)) (by rw [List.map_map]; exact al) fl
  have hp := places c cs 1
  refine run2 hD found ?_
  generalize ((cs.zip (List.range' 1 cs.length)).map fun p => if p.1 = c then [V.n p.2] else []).flatten = l at hp
  have n := run2 hD (eId hd.base (.q l.toArray)) (Den_null_v (reg := reg) hd.toDedupDefs l)
  refine when hD _ n (fun b => ?_) fun b => ?_
  · rw [List.isEmpty_iff.mp b] at hp ⊢
    unfold place
    split at hp
    · simp at hp
    · next h => rw [ite_eq_right h]; exact const hD _ _
  · cases l with
    | nil => simp at b
    | cons x l =>
      unfold place
      split at hp
      · next h => rw [ite_eq_left h, one]; simpa using hp
      · simp at hp

omit hd in
/-- Digits, one point and digits, eighteen digits or fewer in all. -/
def pointed (ds : List Char) : Bool :=
  decide (ds.length ≤ 19) && decide (1 ≤ ds.idxOf '.') && decide (ds.idxOf '.' + 1 < ds.length) &&
    (ds.take (ds.idxOf '.')).all Char.isDigit && (ds.drop (ds.idxOf '.' + 1)).all Char.isDigit

omit hd in
theorem place_eq (c : Char) (cs : List Char) : place c cs = if cs.idxOf c < cs.length then cs.idxOf c + 1 else 0 := by
  unfold place; simp only [List.idxOf_lt_length_iff]

/-- read:kind_isdec: whether a text is a plain decimal. -/
theorem Den_isdec (t : String) : Den defs reg (.s "read:kind_isdec") (.s t) = some (Mu.tv (pointed (signSplit t.toList).2)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.isdec]
  refine run2 hD (Den_signed hd t) ?_
  generalize (signSplit t.toList).1 = g
  generalize (signSplit t.toList).2 = ds
  unfold pointed
  have s1 := one (defs := defs) (reg := reg) (chs ds) [Mu.tv g]
  have len := run2 hD s1 (Den_length_v hd.toDedupDefs (ds.map ch))
  rw [List.length_map] at len
  refine when hD (decide ((19 : Int) < ds.length)) (run2 hD (both hD len (const hD _ _)) (Decimals.Den_gt_i hD _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [decide_eq_false (by omega)]; simp only [Bool.false_and]; exact const hD _ _
  have b := of_decide_eq_false b
  rw [decide_eq_true (by omega), Bool.true_and]
  refine run2 hD (both hD (run2 hD (both hD (const hD (.s ".") _) s1) (Den_idx hd '.' ds (by omega))) s1) ?_
  rw [place_eq]
  generalize ds.idxOf '.' = i
  generalize hp : (if i < ds.length then i + 1 else 0) = p
  have p1 := one (defs := defs) (reg := reg) (.n (p : Nat)) [chs ds]
  have p2 := two (defs := defs) (reg := reg) (.n (p : Nat)) (chs ds) []
  have len := run2 hD p2 (Den_length_v hd.toDedupDefs (ds.map ch))
  rw [List.length_map] at len
  refine when hD (decide ((p : Int) ≤ 1)) (run2 hD (both hD p1 (const hD _ _)) (Den_le_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    have : ¬ (1 ≤ i ∧ i + 1 < ds.length) := by split at hp <;> omega
    rw [← Bool.decide_and, decide_eq_false this]; simp only [Bool.false_and]; exact const hD _ _
  have c := of_decide_eq_false c
  refine when hD (decide ((ds.length : Int) ≤ p)) (run2 hD (both hD p1 len) (Den_ge_n hd.toDedupDefs _ _)) (fun d => ?_) fun d => ?_
  · have d := of_decide_eq_true d
    have : ¬ (1 ≤ i ∧ i + 1 < ds.length) := by split at hp <;> omega
    rw [← Bool.decide_and, decide_eq_false this]; simp only [Bool.false_and]; exact const hD _ _
  have d := of_decide_eq_false d
  have e : p = i + 1 := by split at hp <;> omega
  subst e
  rw [← Bool.decide_and, decide_eq_true (by omega), Bool.true_and]
  have m := Den_minus hd.toDedupDefs (reg := reg) (i + 1 : Nat) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show ((i + 1 : Nat) : Int) - 1 = (i : Nat) by omega] at m
  have f := run2 hD (both hD (run2 hD (both hD p1 (const hD _ _)) m) p2) (Den_firstn hd (reg := reg) (ds.map ch) i (by rw [List.length_map]; omega))
  rw [← List.map_take] at f
  have g := Den_dropn hd (reg := reg) (i + 1) (ds.map ch) (by rw [List.length_map]; omega) (by omega)
  rw [← List.map_drop] at g
  refine when hD _ (run2 hD f (Den_isdigits hd _)) (fun z => ?_) fun z => ?_
  · rw [z, Bool.true_and]; exact run2 hD g (Den_isdigits hd _)
  · rw [z, Bool.false_and]; exact const hD _ _

omit hd in
/-- The digits of a plain decimal as one number, and how many of them stand after the point. -/
def mantissa (ds : List Char) : Nat := digitsVal (ds.take (ds.idxOf '.') ++ ds.drop (ds.idxOf '.' + 1))

def scale (ds : List Char) : Nat := (ds.drop (ds.idxOf '.' + 1)).length

omit hd in
theorem mantissa_lt {ds : List Char} (h : pointed ds = true) : mantissa ds < 10 ^ 18 := by
  simp only [pointed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine Nat.lt_of_lt_of_le (digitsVal_lt _ fun c hc => ?_) (Nat.pow_le_pow_right (by omega) ?_)
  · rcases List.mem_append.mp hc with hc | hc
    · exact h4 c hc
    · exact h5 c hc
  · rw [List.length_append, List.length_take, List.length_drop]; omega

/-- dec:ms_of, of the characters of a plain decimal without its sign. -/
theorem Den_ms_of (ds : List Char) (h : pointed ds = true) :
    Den defs reg (.s "dec:ms_of") (chs ds) = some (.q #[.n (mantissa ds), .n (scale ds)]) := by
  have hD := hd.toDecDefs
  have hm := mantissa_lt h
  simp only [pointed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Den_def defs reg hd.msof]
  have ix := Den_idx hd (reg := reg) '.' ds (by omega)
  rw [place_eq, ite_eq_left (by omega)] at ix
  unfold mantissa at hm ⊢
  unfold scale
  generalize ds.idxOf '.' = i at *
  refine run2 hD (both hD (run2 hD (both hD (const hD (.s ".") _) (eId hd.base _)) ix) (eId hd.base _)) ?_
  have p1 := one (defs := defs) (reg := reg) (.n (i + 1 : Nat)) [chs ds]
  have p2 := two (defs := defs) (reg := reg) (.n (i + 1 : Nat)) (chs ds) []
  have m := Den_minus hd.toDedupDefs (reg := reg) (i + 1 : Nat) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show ((i + 1 : Nat) : Int) - 1 = (i : Nat) by omega] at m
  have f := run2 hD (both hD (run2 hD (both hD p1 (const hD _ _)) m) p2) (Den_firstn hd (reg := reg) (ds.map ch) i (by rw [List.length_map]; omega))
  have g := run2 hD (both hD p1 p2) (Den_dropn hd (reg := reg) (i + 1) (ds.map ch) (by rw [List.length_map]; omega) (by omega))
  have a := run2 hD (both hD f g) (Den_cat_v hd.toDedupDefs _ _)
  rw [← List.map_take, ← List.map_drop, ← List.map_append] at a
  have v := run2 hD a (Den_int hd (ds.take i ++ ds.drop (i + 1)) (fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact h4 c hc
    · exact h5 c hc) (by omega))
  have l := run2 hD g (Den_length_v hd.toDedupDefs _)
  rw [← List.map_drop, List.length_map] at l
  exact both hD (run3 hD (both hD f g) (by rw [Den_cat_v hd.toDedupDefs, ← List.map_take, ← List.map_drop, ← List.map_append]) (Den_int hd (ds.take i ++ ds.drop (i + 1)) (fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact h4 c hc
    · exact h5 c hc) (by omega))) l

omit hd in
/-- The decimal that a text spells: a whole number, or a plain decimal without the zeros at its end. -/
def decimal (t : String) : Int × Nat :=
  let (g, ds) := signSplit t.toList
  if '.' ∈ t.toList then trim (if g then -(mantissa ds : Nat) else mantissa ds) (scale ds) else (number t, 0)

omit hd in
theorem split_cases (cs : List Char) : (signSplit cs).1 = true ∧ cs = '-' :: (signSplit cs).2 ∨ (signSplit cs).1 = false ∧ (signSplit cs).2 = cs := by
  unfold signSplit
  cases cs with
  | nil => right; simp
  | cons c cs => by_cases h : c = '-' <;> simp [h]

/-- dec:parse: the decimal that a whole number or a plain decimal spells. -/
theorem Den_parse (t : String) (h : whole t = true ∨ pointed (signSplit t.toList).2 = true) (hl : t.toList.length < 2 ^ 62) :
    Den defs reg (.s "dec:parse") (.s t) = some (Decimals.obj (decimal t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.parse]
  have q := run2 hD (both hD (run2 hD (both hD (const hD (.s ".") _) (Den_chs hd (reg := reg) t)) (Den_idx hd '.' t.toList (by omega))) (const hD (.n 0) _)) (Den_eq_v hd.toDedupDefs _ _)
  have e : veq (.n (place '.' t.toList : Nat)) (.n 0) = decide (¬ '.' ∈ t.toList) := by
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    unfold place
    constructor
    · intro h z; rw [ite_eq_left z] at h; have := V.n.inj h; omega
    · intro h; rw [ite_eq_right h]; rfl
  rw [e] at q
  show _ = some (Decimals.obj (if '.' ∈ t.toList then trim (if (signSplit t.toList).1 then -(mantissa (signSplit t.toList).2 : Nat) else mantissa (signSplit t.toList).2)
    (scale (signSplit t.toList).2) else (number t, 0)))
  refine when hD _ q (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [ite_eq_right b]
    have w : whole t = true := by
      rcases h with h | h
      · exact h
      · exfalso; apply b
        have : '.' ∈ (signSplit t.toList).2 := by
          simp only [pointed, Bool.and_eq_true, decide_eq_true_eq] at h
          exact List.idxOf_lt_length_iff.mp (by omega)
        rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
        · rw [z]; exact List.mem_cons_of_mem _ this
        · rwa [z] at this
    exact three hD (const hD _ _) (Den_number hd t w) (const hD _ _)
  · have b : '.' ∈ t.toList := by simpa using b
    rw [ite_eq_left b]
    have p : pointed (signSplit t.toList).2 = true := by
      rcases h with h | h
      · exfalso
        have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
          decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        have : '.' ∈ (signSplit t.toList).2 := by
          rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
          · rw [z] at b; simpa using b
          · rwa [z]
        exact absurd (h.1.2 _ this) (by decide)
      · exact h
    have hm := mantissa_lt p
    have hs : scale (signSplit t.toList).2 < 2 ^ 62 := by
      unfold scale; rw [List.length_drop]
      simp only [pointed, Bool.and_eq_true, decide_eq_true_eq] at p; omega
    have ms := Den_ms_of hd (reg := reg) _ p
    refine run3 hD (Den_signed hd t) ?_ (Decimals.Den_mk hD _ _ hs ?_ ?_)
    · refine when hD _ (two _ _ []) (fun g => ?_) fun g => ?_
      · rw [ite_eq_left g]
        refine run3 hD (one _ [_]) ms ?_
        rw [Den_def defs reg hd.negms]
        have n := Den_minus hd.toDedupDefs (reg := reg) 0 (mantissa (signSplit t.toList).2 : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
        rw [Int.zero_sub] at n
        exact both hD (run2 hD (both hD (const hD _ _) (one _ [_])) n) (two _ _ [])
      · rw [ite_eq_right (by rw [g]; decide)]
        exact run2 hD (one _ [_]) ms
    · simp only [MIN]; split <;> omega
    · simp only [MAX]; split <;> omega

/-! ## A decimal written -/

omit hd in
/-- Digits with zeros before them, until one of them stands before the point. -/
def padded (ds : List Char) (s : Nat) : List Char := List.replicate (s + 1 - ds.length) '0' ++ ds

/-- dec:pad. -/
theorem Den_pad (s : Nat) (ds : List Char) :
    Den defs reg (.s "dec:pad") (.q #[chs ds, .n s]) = some (.q #[chs (padded ds s), .n s]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.pad]
  have test : ∀ ds : List Char, Den defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), A("length"), N(1)), N(2)))) (.q #[chs ds, .n s]) =
      some (Mu.tv (decide ((ds.length : Int) ≤ s))) := fun ds => by
    have l := run2 hD (one (reg := reg) (chs ds) [.n s]) (Den_length_v hd.toDedupDefs (ds.map ch))
    rw [List.length_map] at l
    exact run2 hD (both hD l (two _ _ [])) (Den_le_n hd.toDedupDefs _ _)
  generalize hk : s + 1 - ds.length = k
  induction k generalizing ds with
  | zero =>
    have : padded ds s = ds := by unfold padded; rw [hk]; rfl
    rw [this]
    exact W_stop hd.while_ (b := Mu.tv false) (by rw [test, decide_eq_false (by omega)]) rfl
  | succ k ih =>
    refine (W_step hd.while_ (b := Mu.tv true) (by rw [test, decide_eq_true (by omega)]) rfl ?_).trans ((ih ('0' :: ds) (by rw [List.length_cons]; omega)).trans ?_)
    · exact both hD (run2 hD (both hD (const hD _ _) (one _ [_])) (Den_apndl_v hd.toDedupDefs _ _)) (two _ _ [])
    · unfold padded
      rw [List.length_cons, hk, show s + 1 - (ds.length + 1) = k by omega, List.replicate_succ', List.append_assoc]; rfl

omit hd in
/-- Digits with a point before the last s of them. -/
def pointAt (ds : List Char) (s : Nat) : List Char := ds.take (ds.length - s) ++ '.' :: ds.drop (ds.length - s)

/-- dec:utext_frac. -/
theorem Den_frac (ds : List Char) (s : Nat) (hs : s ≤ ds.length) (hl : ds.length < 2 ^ 63 - 1) (hk : ds.length - s < 2 ^ 62) :
    Den defs reg (.s "dec:utext_frac") (.q #[chs ds, .n s]) = some (.s (String.ofList (pointAt ds s))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.frac]
  have s1 := one (defs := defs) (reg := reg) (chs ds) [.n s]
  have l := run2 hD s1 (Den_length_v hd.toDedupDefs (ds.map ch))
  rw [List.length_map] at l
  have m := Den_minus hd.toDedupDefs (reg := reg) (ds.length : Nat) (s : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show (ds.length : Int) - (s : Nat) = ((ds.length - s : Nat) : Int) by omega] at m
  have k := run2 hD (both hD l (two _ _ [])) m
  have f := run2 hD (both hD k s1) (Den_firstn hd (reg := reg) (ds.map ch) (ds.length - s) (by rw [List.length_map]; omega))
  have g := run2 hD (both hD k s1) (Den_dropn hd (reg := reg) (ds.length - s) (ds.map ch) (by rw [List.length_map]; omega) hk)
  have p := run2 hD (both hD (const hD (ch '.') _) g) (Den_apndl_v hd.toDedupDefs _ _)
  have c := run2 hD (both hD f p) (Den_cat_v hd.toDedupDefs _ _)
  have e : (ds.map ch).take (ds.length - s) ++ ch '.' :: (ds.map ch).drop (ds.length - s) = (pointAt ds s).map ch := by
    simp [pointAt]
  rw [e] at c
  exact run2 hD (both hD (const hD _ _) c) (Den_joined hd (pointAt ds s))

omit hd in
/-- How a decimal is written: a whole number as it is, and another with the point before its last s digits. -/
def writing (m : Int) (s : Nat) : List Char :=
  if s = 0 then (toString m).toList else
    (if m < 0 then ['-'] else []) ++ pointAt (padded (Nat.toDigits 10 m.natAbs) s) s

omit hd in
theorem int_written (m : Int) : (toString m).toList = (if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs := by
  cases m with
  | ofNat n =>
    rw [ite_eq_right (by simp)]
    show (toString n).toList = _
    rw [show (toString n).toList = Nat.toDigits 10 n from Nat.toList_repr]; rfl
  | negSucc n =>
    rw [ite_eq_left (by omega)]
    show ("-" ++ toString (n + 1)).toList = _
    rw [String.toList_append, show (toString (n + 1)).toList = Nat.toDigits 10 (n + 1) from Nat.toList_repr]; rfl

/-- system:numtext: a number as text. -/
theorem Den_numtext (m : Int) : Den defs reg (.s "system:numtext") (.n m) = some (.s (toString m)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.numtext]
  have := Den_implode hd.toDedupDefs (reg := reg) "" [.n m] (by simp [isAtomV])
  simp only [List.map_cons, List.map_nil, txt, String.intercalate_singleton] at this
  exact run2 hD (both hD (const hD _ _) (Decimals.single hD (eId hd.base _))) this

/-- dec:text: a decimal as it is written. -/
theorem Den_text (m : Int) (s : Nat) (hs : s < 2 ^ 62) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "dec:text") (Decimals.obj (m, s)) = some (.s (String.ofList (writing m s))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.text]
  have s2 := two (defs := defs) (reg := reg) (.s "decimal") (.n m) [.n (s : Nat)]
  have s3 := third (defs := defs) (reg := reg) (.s "decimal") (.n m) (.n (s : Nat)) []
  have nt := run2 hD s2 (Den_numtext hd m)
  have q := run2 hD (both hD s3 (const hD (.n 0) _)) (Den_eq_v hd.toDedupDefs _ _)
  have e : veq (.n (s : Nat)) (.n 0) = decide (s = 0) := by
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    exact ⟨fun h => by have := V.n.inj h; omega, fun h => by rw [h]; rfl⟩
  rw [e] at q
  unfold writing
  refine when hD _ q (fun b => ?_) fun b => ?_
  · rw [ite_eq_left (of_decide_eq_true b), String.ofList_toList]; exact nt
  have b := of_decide_eq_false b
  rw [ite_eq_right b]
  have hc := Den_chs hd (reg := reg) (toString m)
  rw [int_written] at hc
  have hlen : (Nat.toDigits 10 m.natAbs).length ≤ 19 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr (by simp only [MIN, MAX] at h₁ h₂; omega)
  have hp : (padded (Nat.toDigits 10 m.natAbs) s).length = max (s + 1) (Nat.toDigits 10 m.natAbs).length := by
    unfold padded; rw [List.length_append, List.length_replicate]; omega
  generalize Nat.toDigits 10 m.natAbs = ds at *
  have body : ∀ {f x : V}, Den defs reg f x = some (.q #[chs ds, .n s]) →
      Den defs reg (.q #[.s "COMP", .s "dec:utext_frac", .s "dec:pad", f]) x = some (.s (String.ofList (pointAt (padded ds s) s))) := fun h =>
    run3 hD h (Den_pad hd s ds) (Den_frac hd _ s (by omega) (by omega) (by omega))
  refine when hD (decide (m < 0)) (run2 hD (both hD s2 (const hD _ _)) (Den_lt_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    rw [ite_eq_left c] at hc ⊢
    have hc : Den defs reg (.s "chars") (.s (toString m)) = some (chs ('-' :: ds)) := hc
    have bd := body (both hD (run4 hD s2 (Den_numtext hd m) hc (Den_tail hd '-' ds)) s3)
    have j := Den_implode hd.toDedupDefs (reg := reg) "" [.s "-", .s (String.ofList (pointAt (padded ds s) s))] (by simp [isAtomV])
    have e : String.intercalate "" ([V.s "-", .s (String.ofList (pointAt (padded ds s) s))].map txt) = String.ofList (['-'] ++ pointAt (padded ds s) s) := by
      apply String.toList_injective
      rw [String.toList_intercalate, String.toList_ofList]
      simp [List.intercalate, txt]
    rw [e] at j
    exact run2 hD (both hD (const hD _ _) (both hD (const hD _ _) bd)) j
  · have c := of_decide_eq_false c
    rw [ite_eq_right c] at hc ⊢
    exact body (both hD (run3 hD s2 (Den_numtext hd m) hc) s3)

end

/-! ## What is written is read back -/

theorem toDigits_isDigit (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  have h := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by decide) (by decide)
  have e : ∀ (cs : List Char) (k : Nat), Nat.ofDigitChars 10 cs k = cs.foldl (fun n c => n * 10 + digitVal c) k := fun cs => by
    induction cs with
    | nil => intro k; rfl
    | cons c cs ih => intro k; rw [Nat.ofDigitChars_cons, List.foldl_cons, ih, Nat.mul_comm]; rfl
  rw [e] at h
  exact h

theorem digitsVal_zeros (k : Nat) (ds : List Char) : digitsVal (List.replicate k '0' ++ ds) = digitsVal ds := by
  rw [digitsVal_append]
  suffices digitsVal (List.replicate k '0') = 0 by rw [this]; omega
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, show '0' :: List.replicate k '0' = ['0'] ++ List.replicate k '0' from rfl, digitsVal_append, ih]; simp [digitsVal, digitVal]

theorem split_sign (m : Int) (ds : List Char) (h : ∀ c, ds.head? = some c → c.isDigit = true) :
    signSplit ((if m < 0 then ['-'] else []) ++ ds) = (decide (m < 0), ds) := by
  by_cases hm : m < 0
  · simp [hm, signSplit]
  · rw [ite_eq_right hm, decide_eq_false hm]
    unfold signSplit
    cases ds with
    | nil => simp
    | cons c ds =>
      have : ¬ c = '-' := fun z => absurd (h c rfl) (by rw [z]; decide)
      simp [this]

theorem signed_abs (m : Int) : (if decide (m < 0) = true then -(m.natAbs : Int) else m.natAbs) = m := by
  by_cases h : m < 0 <;> simp [h] <;> omega

theorem pointless {ds : List Char} (h : ∀ c ∈ ds, c.isDigit = true) : '.' ∉ ds := fun z => absurd (h _ z) (by decide)

/-- A whole number that 64 bits hold is read back from its text. -/
theorem whole_back (m : Int) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) : whole (toString m) = true ∧ number (toString m) = m := by
  have hd := toDigits_isDigit m.natAbs
  have hs : signSplit (toString m).toList = (decide (m < 0), Nat.toDigits 10 m.natAbs) := by
    rw [int_written]; exact split_sign m _ fun c h => hd c (List.mem_of_mem_head? h)
  have hl : (Nat.toDigits 10 m.natAbs).length ≤ 19 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr (by simp only [MIN, MAX] at h₁ h₂; omega)
  have hv := digitsVal_toDigits m.natAbs
  have hp : 0 < (Nat.toDigits 10 m.natAbs).length := Nat.length_toDigits_pos
  constructor
  · unfold whole
    rw [hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine ⟨⟨⟨List.ne_nil_of_length_pos hp, hl⟩, hd⟩, ?_⟩
    rw [hv]; simp only [MIN, MAX] at h₁ h₂; split <;> omega
  · unfold number
    rw [hs]
    show (if decide (m < 0) = true then -(digitsVal (Nat.toDigits 10 m.natAbs) : Int) else digitsVal (Nat.toDigits 10 m.natAbs)) = m
    rw [hv]; exact signed_abs m

/-- A decimal is read back from its text: dec:parse of what dec:text writes is the decimal, where it has no zero at its end and
is written with eighteen digits or fewer. -/
theorem decimal_back (m : Int) (s : Nat) (h0 : s = 0 → MIN ≤ m ∧ m ≤ MAX) (h1 : 0 < s → m.natAbs < 10 ^ 18 ∧ s ≤ 17 ∧ m % 10 ≠ 0) :
    (whole (String.ofList (writing m s)) = true ∨ pointed (signSplit (String.ofList (writing m s)).toList).2 = true) ∧
      decimal (String.ofList (writing m s)) = (m, s) := by
  have hd := toDigits_isDigit m.natAbs
  rw [String.toList_ofList]
  unfold decimal
  rw [String.toList_ofList]
  have pos : 0 < (Nat.toDigits 10 m.natAbs).length := Nat.length_toDigits_pos
  by_cases z : s = 0
  · subst z
    have w := whole_back m (h0 rfl).1 (h0 rfl).2
    simp only [writing, ite_true, String.ofList_toList]
    refine ⟨.inl w.1, ?_⟩
    have : '.' ∉ (toString m).toList := by
      rw [int_written, List.mem_append, not_or]
      exact ⟨by split <;> simp, pointless hd⟩
    rw [ite_eq_right this, w.2]
  · obtain ⟨b1, b2, b3⟩ := h1 (by omega)
    have hl : (Nat.toDigits 10 m.natAbs).length ≤ 18 := (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr b1
    have hp : (padded (Nat.toDigits 10 m.natAbs) s).length = max (s + 1) (Nat.toDigits 10 m.natAbs).length := by
      unfold padded; rw [List.length_append, List.length_replicate]; omega
    have hv : digitsVal (padded (Nat.toDigits 10 m.natAbs) s) = m.natAbs := (digitsVal_zeros _ _).trans (digitsVal_toDigits _)
    have hq : ∀ c ∈ padded (Nat.toDigits 10 m.natAbs) s, c.isDigit = true := fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rw [(List.mem_replicate.mp hc).2]; decide
      · exact hd c hc
    unfold writing
    rw [ite_eq_right z]
    generalize padded (Nat.toDigits 10 m.natAbs) s = ds at *
    have hk : 0 < ds.length - s := by omega
    have ix : (pointAt ds s).idxOf '.' = ds.length - s := by
      unfold pointAt
      rw [List.idxOf_append, ite_eq_right (pointless fun c h => hq c (List.mem_of_mem_take h)), List.length_take, List.idxOf_cons]
      simp
    have e1 : (pointAt ds s).take (ds.length - s) = ds.take (ds.length - s) := by
      unfold pointAt; rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
    have e2 : (pointAt ds s).drop (ds.length - s + 1) = ds.drop (ds.length - s) := by
      unfold pointAt
      rw [List.drop_append, List.length_take, Nat.min_eq_left (by omega), List.drop_of_length_le (by rw [List.length_take]; omega), List.nil_append,
        show ds.length - s + 1 - (ds.length - s) = 1 by omega]; rfl
    have len : (pointAt ds s).length = ds.length + 1 := by
      unfold pointAt; rw [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
    have hs : signSplit ((if m < 0 then ['-'] else []) ++ pointAt ds s) = (decide (m < 0), pointAt ds s) :=
      split_sign m _ fun c h => by
        unfold pointAt at h
        have ne : ds.take (ds.length - s) ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
        rw [List.head?_append, List.head?_eq_some_head ne, Option.some_or] at h
        exact hq c (List.mem_of_mem_take (Option.some.inj h ▸ List.head_mem ne))
    rw [hs]
    refine ⟨.inr ?_, ?_⟩
    · show pointed (pointAt ds s) = true
      unfold pointed
      rw [ix, e1, e2, len]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, fun c h => hq c (List.mem_of_mem_take h)⟩, fun c h => hq c (List.mem_of_mem_drop h)⟩
    · have mem : '.' ∈ (if m < 0 then ['-'] else []) ++ pointAt ds s := by simp [pointAt]
      show (if '.' ∈ (if m < 0 then ['-'] else []) ++ pointAt ds s then _ else _) = _
      rw [ite_eq_left mem]
      show trim (if decide (m < 0) = true then -(mantissa (pointAt ds s) : Int) else mantissa (pointAt ds s)) (scale (pointAt ds s)) = (m, s)
      unfold mantissa scale
      rw [ix, e1, e2, List.take_append_drop, hv, signed_abs, List.length_drop, show ds.length - (ds.length - s) = s by omega]
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      unfold trim
      rw [ite_eq_right fun h => b3 (Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero h))]

end Core.Numerals
