import LambdaHost.Core.Addresses
/-
AN ADDRESS WRITTEN WITH COLONS (RFC 4291, section 2.2): its groups of sixteen bits, the run of zeros that :: stands for, and the four numbers that may end it.
-/
namespace Core.Addresses
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on Den_quotient add_n sub_n mul_n div_n gt_n lt_n le_n eq_n len_n num Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs wv)
open Core.Theta (parts)

/-! ## Groups between colons -/

/-- A group of up to four hexadecimal digits. -/
def Group (p : List Char) : Bool := !p.isEmpty && (decide (p.length ≤ 4) && p.all fun c => decide (0 < dig c))

theorem dig_le (c : Char) : dig c ≤ 16 := by
  unfold dig Numerals.place
  split
  · rename_i h; exact List.idxOf_lt_length_of_mem h
  · omega

/-- What a group says: sixteen bits. -/
def hex (p : List Char) : Nat := horner 16 (p.map dig)

section
variable {defs : Defs} {reg : Reg} (hd : AddressDefs defs)
include hd

theorem Den_hextet (p : List Char) (h : Group p = true) : Den defs reg (.s "net:hextet") (.s (String.ofList p)) = some (bv (bits 16 (hex p))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.hextet]
  have g : ∀ d ∈ p.map dig, 0 < d ∧ d ≤ 16 := fun d m => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp m
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
    exact ⟨by simpa using List.all_eq_true.mp this c hc, dig_le c⟩
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList p)
  rw [String.toList_ofList] at c
  have dg := run2 hD c (Den_digits hd p)
  rw [show (p.map fun c => V.n (dig c : Nat)) = (p.map dig).map fun d : Nat => V.n d by rw [List.map_map]; rfl] at dg
  have di := Den_distl_v hd.toDedupDefs (reg := reg) (.n 16) ((p.map dig).map fun d : Nat => V.n d)
  rw [show ((p.map dig).map fun d : Nat => V.n d).map (fun y => V.q #[.n 16, y]) = (p.map dig).map fun d => rd 16 d by rw [List.map_map, List.map_map, List.map_map]; rfl] at di
  have rv := Den_backward hd (reg := reg) ((p.map dig).map fun d => rd 16 d)
  rw [← List.map_reverse] at rv
  have b := horner_bound 16 (by decide) (p.map dig) fun d m => (g d m).2
  exact run4 hD (both hD (run3 hD (both hD (const hD _ _) dg) di rv) (const hD _ _)) (Den_apndr' hd.toDedupDefs _ _) (Den_horner hd 16 (p.map dig) (by decide) g) (Den_bits16 hd _ (by omega))

omit hd in
/-- The groups before the first empty one. -/
def upto (ps : List (List Char)) : List (List Char) := ps.takeWhile fun p => !p.isEmpty

theorem Den_upto (ps : List (List Char)) : Den defs reg (.s "net:upto_empty") (wv ps) = some (wv (upto ps)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.upto]
  refine run3 hD (both hD (const hD _ _) (eId hd.base _)) (z := .q #[wv (upto ps), wv (ps.dropWhile fun p => !p.isEmpty)]) ?_ (one _ [_])
  suffices ∀ (ps acc : List (List Char)), Den defs reg _ (.q #[wv acc, wv ps]) = some (.q #[wv (acc ++ upto ps), wv (ps.dropWhile fun p => !p.isEmpty)]) from this ps []
  intro ps
  induction ps with
  | nil =>
    intro acc
    rw [upto, List.takeWhile_nil, List.append_nil]
    refine W_stop hd.while_ (when hD true (run2 hD (two _ _ []) (Den_null_v hd.toDedupDefs [])) (fun _ => const hD _ _) fun h => by cases h) rfl
  | cons p ps ih =>
    intro acc
    have s2 := two (defs := defs) (reg := reg) (wv acc) (wv (p :: ps)) []
    have q := run2 hD (run2 hD (both hD (run2 hD s2 (one _ _)) (const hD (.s (String.ofList [])) _)) (Den_eq_v hd.toDedupDefs _ _)) (Den_not_v hd.toDedupDefs _)
    rw [Texts.veq_text, show decide (p = []) = p.isEmpty by cases p <;> rfl] at q
    have t := when hD (f := .q #[.s "CONST", .s "F"]) false (reg := reg) (run2 hD s2 (Den_null_v hd.toDedupDefs (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)))) (fun h => by cases h) fun _ => q
    cases e : p.isEmpty with
    | true =>
      rw [e] at t
      rw [upto, List.takeWhile_cons_of_neg (by simp [e]), List.dropWhile_cons_of_neg (by simp [e]), List.append_nil]
      exact W_stop hd.while_ t rfl
    | false =>
      rw [e] at t
      rw [upto, List.takeWhile_cons_of_pos (by simp [e]), List.dropWhile_cons_of_pos (by simp [e])]
      have b := both hD (run2 hD (both hD (one (wv acc) [wv (p :: ps)]) (run2 hD s2 (one _ _))) (Den_apndr' hd.toDedupDefs (acc.map fun p => V.s (String.ofList p)) (V.s (String.ofList p))))
        (run2 hD s2 (Den_tl_v hd.toDedupDefs (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))))
      refine (W_step hd.while_ t rfl b).trans ?_
      have := ih (acc ++ [p])
      rw [wv, List.map_append, List.append_assoc] at this
      exact this

omit hd in
/-- Groups at an end of an address, where none are written as an empty one. -/
def atEnd (l : List (List Char)) : List (List Char) := if l = [] then [[]] else l

omit hd in
/-- Groups before two colons and groups after them, with groups of 0 between to make eight; none where the pieces are not those of one pair of colons. -/
def filled (a b ps : List (List Char)) : List (List Char) :=
  if ps = atEnd a ++ [] :: atEnd b ∧ a.length + b.length < 8 then a ++ (List.replicate (8 - (a.length + b.length)) ['0'] ++ b) else []

omit hd in
theorem wv_inj (a b : List (List Char)) : veq (wv a) (wv b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
  constructor
  · intro h
    have h := congrArg Array.toList (V.q.inj h)
    exact (List.map_inj_right fun x y e => by have := congrArg String.toList (V.s.inj e); simpa using this).mp h
  · intro h; rw [h]

theorem Den_filled (a b ps : List (List Char)) (ha : a.length < 2 ^ 60) (hb : b.length < 2 ^ 60) :
    Den defs reg (.s "net:filled") (.q #[wv a, wv b, wv ps]) = some (wv (filled a b ps)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.filled]
  have s1 := one (defs := defs) (reg := reg) (wv a) [wv b, wv ps]
  have s2 := two (defs := defs) (reg := reg) (wv a) (wv b) [wv ps]
  have s3 := third (defs := defs) (reg := reg) (wv a) (wv b) (wv ps) []
  have la := Den_length_v hd.toDedupDefs (reg := reg) (a.map fun p => V.s (String.ofList p))
  have lb := Den_length_v hd.toDedupDefs (reg := reg) (b.map fun p => V.s (String.ofList p))
  rw [List.length_map] at la lb
  have both_ := add_n hd.toDecDefs (run2 hD s1 la) (run2 hD s2 lb) (by omega)
  have end_ : ∀ l : List (List Char), Den defs reg (lam% S(A("COND"), A("null"), K(S(A(""))), A("id"))) (wv l) = some (wv (atEnd l)) := fun l => by
    have n := Den_null_v hd.toDedupDefs (reg := reg) (l.map fun p => V.s (String.ofList p))
    rw [List.isEmpty_map] at n
    cases l with
    | nil => exact when hD _ n (fun _ => const hD (wv [[]]) _) fun h => by cases h
    | cons p l => exact when hD _ n (fun h => by cases h) fun _ => by rw [atEnd, ite_eq_right (by simp)]; exact eId hd.base _
  have join : ∀ x y : List (List Char), Den defs reg (.s "cat") (.q #[wv x, wv y]) = some (wv (x ++ y)) := fun x y => by
    refine (Den_cat_v hd.toDedupDefs _ _).trans ?_
    rw [← List.map_append]; rfl
  have all := run2 hD (both hD (run2 hD s1 (end_ a)) (run2 hD (both hD (const hD (wv [[]]) _) (run2 hD s2 (end_ b))) (join _ _))) (join _ _)
  have q := run2 hD (both hD s3 all) (Den_eq_v hd.toDedupDefs _ _)
  rw [wv_inj, List.singleton_append] at q
  have t := Texts.andThen hd.toTextDefs q fun _ => lt_n hd.toDecDefs both_ (num hd.toDecDefs _ 8)
  unfold filled
  rw [← Bool.decide_and] at t
  refine when hD _ t (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    rw [ite_eq_left h]
    have io := sub_n hd.toDecDefs (num hd.toDecDefs _ 8) both_ (by omega) (by omega)
    have it := Den_iota hd.toDedupDefs (reg := reg) (8 - (a.length + b.length)) (by omega)
    have zs := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% K(A("0"))) (fun i : Nat => V.n ((1 + i : Nat) : Int)) (fun _ => V.s (String.ofList ['0'])) (List.range (8 - (a.length + b.length))) fun i _ => const hD _ _
    rw [List.map_const', List.length_range] at zs
    have zs : Den defs reg _ _ = some (wv (List.replicate (8 - (a.length + b.length)) ['0'])) := zs.trans (by rw [wv, List.map_replicate])
    exact run2 hD (both hD s1 (run2 hD (both hD (run3 hD io it zs) s2) (join _ _))) (join _ _)
  · rw [ite_eq_right (of_decide_eq_false h)]; exact const hD _ _

omit hd in
/-- **The eight groups of an address, as its pieces between colons write them**: two colons beside each other, once at most, stand for the groups of 0 that
are missing. -/
def groups (ps : List (List Char)) : List (List Char) := if [] ∈ ps then filled (upto ps) (upto ps.reverse).reverse ps else ps

omit hd in
theorem upto_all (a : List (List Char)) (h : [] ∉ a) (r : List (List Char)) : upto (a ++ [] :: r) = a ∧ upto a = a := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons p a ih =>
    have hp : p.isEmpty = false := by cases p with | nil => exact absurd (by simp) h | cons => rfl
    obtain ⟨x, y⟩ := ih fun m => h (List.mem_cons_of_mem _ m)
    unfold upto at *
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simp [hp]), List.takeWhile_cons_of_pos (by simp [hp]), x, y]
    exact ⟨rfl, rfl⟩

omit hd in
/-- **What two colons write, and that nothing else leaves groups out**: pieces with an empty one among them are read as eight groups exactly when they are the
groups before ::, and those after it, fewer than eight, and then the missing ones are groups of 0. -/
theorem groups_colons (ps gs : List (List Char)) (h : [] ∈ ps) :
    groups ps = gs ∧ gs ≠ [] ↔ ∃ a b, [] ∉ a ∧ [] ∉ b ∧ a.length + b.length < 8 ∧ ps = atEnd a ++ [] :: atEnd b ∧ gs = a ++ (List.replicate (8 - (a.length + b.length)) ['0'] ++ b) := by
  have free : ∀ l : List (List Char), [] ∉ upto l := fun l m => by
    have := List.all_eq_true.mp (List.all_takeWhile (p := fun p : List Char => !p.isEmpty) (l := l)) [] m
    simp at this
  unfold groups
  rw [ite_eq_left h]
  constructor
  · rintro ⟨e, ne⟩
    unfold filled at e
    split at e
    · rename_i g
      exact ⟨_, _, free _, fun m => free _ (List.mem_reverse.mp m), g.2, g.1, e.symm⟩
    · exact absurd e.symm ne
  · rintro ⟨a, b, ha, hb, hl, e, rfl⟩
    have ua : upto ps = a := by
      rw [e, atEnd]
      split
      · rename_i z; rw [z]; rfl
      · exact (upto_all a ha _).1
    have ub : (upto ps.reverse).reverse = b := by
      rw [e, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, atEnd]
      split
      · rename_i z; rw [z]; rfl
      · rw [(upto_all b.reverse (by simpa using hb) _).1, List.reverse_reverse]
    rw [ua, ub, filled, ite_eq_left ⟨e, hl⟩]
    refine ⟨rfl, fun n => ?_⟩
    have := congrArg List.length n
    simp at this
    omega

theorem Den_groups (ps : List (List Char)) (hl : ps.length < 2 ^ 60) : Den defs reg (.s "net:groups") (wv ps) = some (wv (groups ps)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.groups]
  have m := run3 hD (both hD (const hD (.s (String.ofList [])) _) (eId hd.base _)) (Texts.Den_text_in hd.toTextDefs [] ps) (Den_not_v (reg := reg) hd.toDedupDefs _)
  have sm : ∀ l : List (List Char), (upto l).length ≤ l.length := fun l => (List.takeWhile_sublist _).length_le
  unfold groups
  refine when hD _ m (fun h => ?_) fun h => ?_
  · rw [ite_eq_right (by simpa using h)]; exact eId hd.base _
  · rw [ite_eq_left (by simpa using h)]
    have r1 := Den_backward hd (reg := reg) (ps.map fun p => V.s (String.ofList p))
    have r2 := Den_backward hd (reg := reg) ((upto ps.reverse).map fun p => V.s (String.ofList p))
    rw [← List.map_reverse] at r1 r2
    have a := sm ps
    have b := sm ps.reverse
    rw [List.length_reverse] at b
    exact run2 hD (three hD (Den_upto hd ps) (run3 hD r1 (Den_upto hd ps.reverse) r2) (eId hd.base _)) (Den_filled hd _ _ _ (by omega) (by rw [List.length_reverse]; omega))

omit hd in
/-- **An address with colons as its 128 bits**: eight groups of up to four hexadecimal digits. -/
def colons (ps : List (List Char)) : List Nat := if (groups ps).length = 8 ∧ (groups ps).all Group = true then (groups ps).flatMap fun p => bits 16 (hex p) else []

theorem Den_group (p : List Char) : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A(""))))), S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), A("length"), A("chars")), K(N(4)))),
    S(A("COMP"), S(A("COMP"), A("fp:and_all"), S(A("ALPHA"), S(A("COMP"), A("gt"), S(A("CONS"), A("id"), K(N(0)))))), A("net:digits"), A("chars")), K(A("F"))), K(A("F")))) (.s (String.ofList p)) = some (Mu.tv (Group p)) := by
  have hD := hd.toDecDefs
  have q := run2 hD (run2 hD (both hD (eId hd.base _) (const hD (.s (String.ofList [])) (.s (String.ofList p)))) (Den_eq_v (reg := reg) hd.toDedupDefs _ _)) (Den_not_v hd.toDedupDefs _)
  rw [Texts.veq_text, show decide (p = []) = p.isEmpty by cases p <;> rfl] at q
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList p)
  rw [String.toList_ofList] at c
  have len : Den defs reg (.q #[.s "COMP", .s "length", .s "chars"]) (.s (String.ofList p)) = some (.n p.length) := by
    have := len_n hd.toDecDefs c
    rwa [List.length_map] at this
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) _ (fun c : Char => V.n (dig c : Nat)) (fun c => Mu.tv (decide (0 < dig c))) p fun c _ => gt_n hd.toDecDefs (eId hd.base _) (num hd.toDecDefs _ 0)
  have an := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) (p.map fun c => decide (0 < dig c))
  rw [List.map_map, List.all_map, show (id ∘ fun c : Char => decide (0 < dig c)) = fun c => decide (0 < dig c) from rfl] at an
  exact Texts.andThen hd.toTextDefs q fun _ => Texts.andThen hd.toTextDefs (le_n hd.toDecDefs len (num hd.toDecDefs _ 4)) fun _ => run3 hD c (Den_digits hd p) (run2 hD al an)

theorem Den_colons (ps : List (List Char)) (hl : ps.length < 2 ^ 60) : Den defs reg (.s "net:colons") (wv ps) = some (bv (colons ps)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.colons]
  refine run2 hD (Den_groups hd ps hl) ?_
  unfold colons
  generalize groups ps = gs
  have len := Den_length_v hd.toDedupDefs (reg := reg) (gs.map fun p => V.s (String.ofList p))
  rw [List.length_map] at len
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) _ (fun p => V.s (String.ofList p)) (fun p => Mu.tv (Group p)) gs fun p _ => Den_group hd p
  have an := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) (gs.map Group)
  rw [List.map_map, List.all_map, show (id ∘ Group) = Group from rfl] at an
  have t := Texts.andThen hd.toTextDefs (eq_n hd.toDecDefs len (num hd.toDecDefs _ 8)) fun _ => run2 hD al an
  have e : (decide (gs.length = 8) && gs.all Group) = decide (gs.length = 8 ∧ gs.all Group = true) := by rw [Bool.eq_iff_iff]; simp
  rw [e] at t
  refine when hD _ t (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    rw [ite_eq_left h]
    have hx := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "net:hextet") (fun p => V.s (String.ofList p)) (fun p => bv (bits 16 (hex p))) gs fun p m => Den_hextet hd p (List.all_eq_true.mp h.2 p m)
    have fl := Den_flatten hd.toBaseDefs (reg := reg) (gs.map fun p => (bits 16 (hex p)).map fun b : Nat => V.n b)
    rw [List.map_map] at fl
    refine (run2 hD hx fl).trans ?_
    rw [bv, List.flatMap_def, List.map_flatten, List.map_map]; rfl
  · rw [ite_eq_right (of_decide_eq_false h)]; exact const hD _ _

omit hd in
theorem within_one (cs : List Char) (c : Char) : Texts.within cs [c] = decide (c ∈ cs) := by
  rw [Bool.eq_iff_iff, Texts.within_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, rfl⟩; simp
  · intro h; obtain ⟨a, b, e⟩ := List.append_of_mem h; exact ⟨a, b, by rw [e]; simp⟩

theorem Den_has (cs : List Char) (c : Char) (hl : cs.length < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "text:contains", .q #[.s "CONS", .s "id", .q #[.s "CONST", ch c]]]) (.s (String.ofList cs)) = some (Mu.tv (decide (c ∈ cs))) := by
  have := Texts.Den_contains hd.toTextDefs (reg := reg) (String.ofList cs) (String.singleton c) (by simpa using hl)
  rw [String.toList_ofList, Letters.single_list, within_one] at this
  exact run2 hd.toDecDefs (both hd.toDecDefs (eId hd.base _) (const hd.toDecDefs _ _)) this

omit hd in
theorem parts_count (c : Char) : ∀ cs : List Char, (parts c cs).length ≤ cs.length + 1
  | [] => by simp [parts]
  | x :: cs => by
    have := parts_count c cs
    unfold parts
    split <;> simp_all <;> split <;> simp_all <;> omega

omit hd in
/-- The 96 first bits of one address and the 32 last of another, where both are addresses. -/
def halves (a b : List Nat) : List Nat := if a = [] ∨ b = [] then [] else a.take 96 ++ b.drop 96

omit hd in
/-- **An address as it is written, in 128 bits, and no bits where the text writes none**: with colons as RFC 4291 has it, the last 32 bits also as four
numbers with points; without them as a host of a URL. -/
def address (cs : List Char) : List Nat :=
  if ':' ∈ cs then
    let ps := parts ':' cs
    let z := ps.getLast?.getD []
    if '.' ∈ z then halves (colons (ps.dropLast ++ [['0'], ['0']])) (quad z) else colons ps
  else inet cs

omit hd in
theorem part_short (c : Char) : ∀ cs : List Char, ∀ p ∈ parts c cs, p.length ≤ cs.length
  | [], p, h => by simp [parts] at h; simp [h]
  | x :: cs, p, h => by
    have ih := part_short c cs
    simp only [parts] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := ih p h; simp only [List.length_cons]; omega
    · split at h
      · simp at h; subst h; simp
      · next q qs hq =>
        rcases List.mem_cons.mp h with rfl | h
        · have := ih q (by simp [hq]); simp only [List.length_cons]; omega
        · have := ih p (by simp [hq, h]); simp only [List.length_cons]; omega

omit hd in
theorem colons_length (ps : List (List Char)) : colons ps = [] ∨ (colons ps).length = 128 := by
  unfold colons
  split
  · rename_i h
    have : ∀ gs : List (List Char), (gs.flatMap fun p => bits 16 (hex p)).length = 16 * gs.length := fun gs => by
      induction gs with
      | nil => rfl
      | cons g gs ih => rw [List.flatMap_cons, List.length_append, ih, bits_length, List.length_cons]; omega
    exact Or.inr (by rw [this, h.1])
  · exact Or.inl rfl

omit hd in
theorem mapped_length (v : Option Nat) : mapped v = [] ∨ (mapped v).length = 128 := by
  cases v with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (by rw [mapped, List.length_append, bits_length]; rfl)

omit hd in
/-- An address has 128 bits, and a text that writes none has none. -/
theorem address_length (cs : List Char) : address cs = [] ∨ (address cs).length = 128 := by
  unfold address halves
  simp only
  split
  · split
    · split
      · exact Or.inl rfl
      · rename_i h
        obtain ⟨h1, h2⟩ := not_or.mp h
        have a := (colons_length _).resolve_left h1
        have b := (mapped_length _).resolve_left h2
        have b : (quad _).length = 128 := b
        exact Or.inr (by rw [List.length_append, List.length_take, List.length_drop, a, b]; rfl)
    · exact colons_length _
  · exact mapped_length _

theorem Den_address (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.s "net:address") (.s (String.ofList cs)) = some (bv (address cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.address]
  unfold address
  refine when hD _ (Den_has hd cs ':' (by omega)) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (of_decide_eq_true h)]
    simp only
    have pc := Theta.Den_pieces hd.cut (reg := reg) ':' (String.ofList cs)
    rw [String.toList_ofList] at pc
    refine run2 hD (run2 hD (both hD (const hD (ch ':') _) (eId hd.base _)) pc) ?_
    have ne := Theta.parts_some ':' cs
    have cnt := parts_count ':' cs
    have short : ∀ p ∈ parts ':' cs, p.length ≤ cs.length := fun p m => part_short ':' cs p m
    generalize parts ':' cs = ps at *
    cases ps with
    | nil => exact absurd rfl ne
    | cons p ps =>
      have r := Den_1r hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
      rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)).getLast (by simp) = V.s (String.ofList ((p :: ps).getLast (by simp))) from
        List.getLast_map (f := fun p => V.s (String.ofList p)) (l := p :: ps) (by simp)] at r
      have sz := short _ (List.getLast_mem (l := p :: ps) (by simp))
      rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some]
      generalize (p :: ps).getLast _ = z at *
      have hz := run2 hD (both hD r (const hD (ch '.') _)) (by
        have := Texts.Den_contains hd.toTextDefs (reg := reg) (String.ofList z) (String.singleton '.') (by simp; omega)
        rwa [String.toList_ofList, Letters.single_list, within_one] at this)
      refine when hD _ hz (fun h => ?_) fun h => ?_
      · rw [ite_eq_left (of_decide_eq_true h)]
        have dl := Den_tlr_v hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
        rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)) = (p :: ps).map fun p => V.s (String.ofList p) from rfl, ← List.map_dropLast] at dl
        have ct := Den_cat_v hd.toDedupDefs (reg := reg) ((p :: ps).dropLast.map fun p => V.s (String.ofList p)) ([['0'], ['0']].map fun p => V.s (String.ofList p))
        rw [← List.map_append] at ct
        have dn := (List.dropLast_sublist (p :: ps)).length_le
        have a := run3 hD (both hD dl (const hD (wv [['0'], ['0']]) _)) ct (Den_colons hd ((p :: ps).dropLast ++ [['0'], ['0']]) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega))
        have b := run2 hD r (Den_quad hd z)
        refine run2 hD (both hD a b) ?_
        have la := colons_length ((p :: ps).dropLast ++ [['0'], ['0']])
        have lb : quad z = [] ∨ (quad z).length = 128 := mapped_length _
        generalize colons ((p :: ps).dropLast ++ [['0'], ['0']]) = x at *
        generalize quad z = y at *
        have s1 := one (defs := defs) (reg := reg) (bv x) [bv y]
        have s2 := two (defs := defs) (reg := reg) (bv x) (bv y) []
        have nx := run2 hD s1 (Den_null_v hd.toDedupDefs (x.map fun b : Nat => V.n b))
        have ny := run2 hD s2 (Den_null_v hd.toDedupDefs (y.map fun b : Nat => V.n b))
        rw [List.isEmpty_map] at nx ny
        unfold halves
        refine when hD _ nx (fun h => ?_) fun hx => when hD _ ny (fun h => ?_) fun hy => ?_
        · rw [ite_eq_left (Or.inl (by simpa using h))]; exact const hD _ _
        · rw [ite_eq_left (Or.inr (by simpa using h))]; exact const hD _ _
        · rw [ite_eq_right (by rintro (rfl | rfl) <;> simp_all)]
          have la := la.resolve_left (by rintro rfl; cases hx)
          have lb := lb.resolve_left (by rintro rfl; cases hy)
          have t := Den_take hd.onBase (reg := reg) (x.map fun b : Nat => V.n b) 96 (by rw [List.length_map]; omega)
          have d := Den_drop hd.toDedupDefs (reg := reg) (y.map fun b : Nat => V.n b) 96 (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
          rw [← List.map_take] at t
          rw [← List.map_drop] at d
          refine (run2 hD (both hD (run2 hD (both hD s1 (num hd.toDecDefs _ 96)) t) (run2 hD (both hD s2 (num hd.toDecDefs _ 96)) d)) (Den_cat_v hd.toDedupDefs _ _)).trans ?_
          rw [← List.map_append]; rfl
      · rw [ite_eq_right (of_decide_eq_false h)]; exact Den_colons hd _ (by omega)
  · rw [ite_eq_right (of_decide_eq_false h)]; exact Den_inet hd cs

end
end Core.Addresses
