import LambdaHost.Core.AddressGroups
/-
THE HOST THAT A URL NAMES, as the URL Standard reads it: without the blanks, the scheme, the credentials, the port and the path, and with its percent signs read.
-/
namespace Core.Addresses
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on Den_quotient add_n sub_n mul_n div_n gt_n lt_n le_n eq_n len_n num Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs wv)
open Core.Theta (parts)

/-! ## The host of a URL -/

section
variable {defs : Defs} {reg : Reg} (hd : AddressDefs defs)
include hd

omit hd in
/-- What a character of a URL is read as: blanks and the ends of lines are none of it, and a backslash is a slash. -/
def spaceOf (c : Char) : List Char := if c ∈ [' ', '\t', '\n', '\r'] then [] else if c = '\\' then ['/'] else [c]

theorem Den_char_in (c : Char) (ks : List Char) : Den defs reg (.s "theta:member") (.q #[ch c, chs ks]) = some (Mu.tv (decide (c ∈ ks))) := by
  have := Texts.Den_text_in hd.toTextDefs (reg := reg) [c] (ks.map fun k => [k])
  rw [List.map_map] at this
  refine (show _ = _ from this).trans (congrArg (fun b => some (Mu.tv b)) ?_)
  rw [decide_eq_decide]; simp

theorem Den_spaceless (cs : List Char) : Den defs reg (.s "net:spaceless") (.s (String.ofList cs)) = some (.s (String.ofList (cs.flatMap spaceOf))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.spaceless]
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) _ ch (fun c => chs (spaceOf c)) cs fun c _ =>
    when hD _ (run2 hD (both hD (eId hd.base _) (const hD _ _)) (Den_char_in hd c [' ', '\t', '\n', '\r'])) (f := lam% K(S()))
      (fun h => by rw [spaceOf, ite_eq_left (of_decide_eq_true h)]; exact const hD _ _) fun h => by
        rw [spaceOf, ite_eq_right (of_decide_eq_false h)]
        refine when hD (f := lam% S(A("CONS"), K(A("/")))) (g := lam% S(A("CONS"), A("id"))) _ (Letters.Den_is hd.toCaseDefs c '\\') (fun h => ?_) fun h => ?_
        · rw [ite_eq_left (of_decide_eq_true h)]; exact single hD (const hD (ch '/') _)
        · rw [ite_eq_right (of_decide_eq_false h)]; exact single hD (eId hd.base _)
  have fl := Den_flatten hd.toBaseDefs (reg := reg) (cs.map fun c => (spaceOf c).map ch)
  rw [List.map_map] at fl
  rw [show (cs.map fun c => (spaceOf c).map ch).flatten = (cs.flatMap spaceOf).map ch by rw [List.flatMap_def, List.map_flatten, List.map_map]; rfl] at fl
  exact run2 hD (both hD (const hD _ _) (run3 hD c al fl)) (Letters.Den_joined hd.toCaseDefs _)

/-- What stands before the path, the question and the place in a page. -/
theorem Den_until (cs : List Char) : Den defs reg (.s "net:until") (.s (String.ofList cs)) = some (.s (String.ofList (cs.takeWhile fun c => !decide (c ∈ ['/', '?', '#'])))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.until_]
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  refine run2 hD (both hD (const hD _ _) (run3 hD (both hD (const hD _ _) c) (z := .q #[chs (cs.takeWhile fun c => !decide (c ∈ ['/', '?', '#'])), chs (cs.dropWhile fun c => !decide (c ∈ ['/', '?', '#']))]) ?_ (one _ [_])))
    (Letters.Den_joined hd.toCaseDefs _)
  suffices ∀ (ps acc : List Char), Den defs reg _ (.q #[chs acc, chs ps]) = some (.q #[chs (acc ++ ps.takeWhile fun c => !decide (c ∈ ['/', '?', '#'])), chs (ps.dropWhile fun c => !decide (c ∈ ['/', '?', '#']))]) from this cs []
  intro ps
  induction ps with
  | nil =>
    intro acc
    rw [List.takeWhile_nil, List.append_nil]
    exact W_stop hd.while_ (when hD true (run2 hD (two _ _ []) (Den_null_v hd.toDedupDefs [])) (fun _ => const hD _ _) fun h => by cases h) rfl
  | cons p ps ih =>
    intro acc
    have s2 := two (defs := defs) (reg := reg) (chs acc) (chs (p :: ps)) []
    have q := run2 hD (run2 hD (both hD (run2 hD s2 (one _ _)) (const hD _ _)) (Den_char_in hd p ['/', '?', '#'])) (Den_not_v hd.toDedupDefs _)
    have t := when hD (f := .q #[.s "CONST", .s "F"]) false (reg := reg) (run2 hD s2 (Den_null_v hd.toDedupDefs (ch p :: ps.map ch))) (fun h => by cases h) fun _ => q
    cases e : !decide (p ∈ ['/', '?', '#']) with
    | false =>
      rw [e] at t
      rw [List.takeWhile_cons_of_neg (by rw [e]; decide), List.dropWhile_cons_of_neg (by rw [e]; decide), List.append_nil]
      exact W_stop hd.while_ t rfl
    | true =>
      rw [e] at t
      rw [List.takeWhile_cons_of_pos (by rw [e]), List.dropWhile_cons_of_pos (by rw [e])]
      have b := both hD (run2 hD (both hD (one (chs acc) [chs (p :: ps)]) (run2 hD s2 (one _ _))) (Den_apndr' hd.toDedupDefs (acc.map ch) (ch p))) (run2 hD s2 (Den_tl_v hd.toDedupDefs (ch p) (ps.map ch)))
      refine (W_step hd.while_ t rfl b).trans ?_
      have := ih (acc ++ [p])
      rw [chs, List.map_append, List.append_assoc] at this
      exact this

/-- Characters without those at their start that pass a test. -/
theorem Den_pass (p : V) (f : Char → Bool) (h : ∀ c cs, Den defs reg p (chs (c :: cs)) = some (Mu.tv (f c))) (cs : List Char) :
    Den defs reg (.q #[.s "WHILE", .q #[.s "COND", .s "null", .q #[.s "CONST", .s "F"], p], .s "tl"]) (chs cs) = some (chs (cs.dropWhile f)) := by
  have hD := hd.toDecDefs
  induction cs with
  | nil => exact W_stop hd.while_ (when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun h => by cases h) rfl
  | cons c cs ih =>
    have t := when hD (f := .q #[.s "CONST", .s "F"]) false (reg := reg) (Den_null_v hd.toDedupDefs (ch c :: cs.map ch)) (fun h => by cases h) fun _ => h c cs
    cases e : f c with
    | false => rw [e] at t; rw [List.dropWhile_cons_of_neg (by rw [e]; decide)]; exact W_stop hd.while_ t rfl
    | true => rw [e] at t; rw [List.dropWhile_cons_of_pos e]; exact (W_step hd.while_ t rfl (Den_tl_v hd.toDedupDefs (ch c) (cs.map ch))).trans ih

theorem Den_first_is (d c : Char) (cs : List Char) : Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", ch d]]]) (chs (c :: cs)) = some (Mu.tv (decide (c = d))) := by
  have hD := hd.toDecDefs
  have := run2 hD (both hD (one (reg := reg) (ch c) (cs.map ch)) (const hD (ch d) _)) (Den_eq_v hd.toDedupDefs _ _)
  rwa [Numerals.veq_ch] at this

theorem Den_unslashed (cs : List Char) : Den defs reg (.s "net:unslashed") (.s (String.ofList cs)) = some (.s (String.ofList (cs.dropWhile fun c => decide (c = '/')))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unslashed]
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  exact run2 hD (both hD (const hD _ _) (run2 hD c (Den_pass hd _ _ (Den_first_is hd '/') cs))) (Letters.Den_joined hd.toCaseDefs _)

theorem Den_after_colon (cs : List Char) : Den defs reg (.s "net:after_colon") (.s (String.ofList cs)) = some (.s (String.ofList (cs.dropWhile fun c => !decide (c = ':')).tail)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.after_colon]
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  have tl : ∀ l : List Char, Den defs reg (lam% S(A("COND"), A("null"), A("id"), A("tl"))) (chs l) = some (chs l.tail) := fun l => by
    have n := Den_null_v hd.toDedupDefs (reg := reg) (l.map ch)
    rw [List.isEmpty_map] at n
    cases l with
    | nil => exact when hD _ n (fun _ => eId hd.base _) fun h => by cases h
    | cons x l => exact when hD _ n (fun h => by cases h) fun _ => Den_tl_v hd.toDedupDefs (ch x) (l.map ch)
  exact run2 hD (both hD (const hD _ _) (run3 hD c (Den_pass hd _ _ (fun x l => run2 hD (Den_first_is hd ':' x l) (Den_not_v hd.toDedupDefs _)) cs) (tl _))) (Letters.Den_joined hd.toCaseDefs _)

omit hd in
/-- What stands before the first of a character. -/
def before (c : Char) (cs : List Char) : List Char := cs.takeWhile fun x => !decide (x = c)

omit hd in
theorem parts_first (c : Char) : ∀ cs : List Char, ∃ ps, parts c cs = before c cs :: ps
  | [] => ⟨[], rfl⟩
  | x :: cs => by
    obtain ⟨ps, h⟩ := parts_first c cs
    simp only [parts, before]
    split
    · rename_i e; rw [List.takeWhile_cons_of_neg (by simp [e])]; exact ⟨_, rfl⟩
    · rename_i e; rw [List.takeWhile_cons_of_pos (by simp [e]), h]; exact ⟨ps, rfl⟩

theorem Den_before (c : Char) (cs : List Char) : Den defs reg (.q #[.s "COMP", .n 1, .q #[.s "COMP", .s "text:pieces", .q #[.s "CONS", .q #[.s "CONST", ch c], .s "id"]]]) (.s (String.ofList cs)) =
    some (.s (String.ofList (before c cs))) := by
  have hD := hd.toDecDefs
  have pc := Theta.Den_pieces hd.cut (reg := reg) c (String.ofList cs)
  rw [String.toList_ofList] at pc
  obtain ⟨ps, h⟩ := parts_first c cs
  rw [h] at pc
  exact run2 hD (run2 hD (both hD (const hD (ch c) _) (eId hd.base _)) pc) (one _ _)

omit hd in
/-- The names of the ways to ask that a URL opens with, a slash or none after them. -/
def WAYS : List (List Char) := ["http".toList, "https".toList, "ws".toList, "wss".toList, "ftp".toList]

omit hd in
/-- What a URL says before its path: its host, and before that and after it who asks and the port. -/
def authority (cs : List Char) : List Char :=
  (if Texts.within cs "://".toList = true ∨ (before ':' cs).map Char.toLower ∈ WAYS then ((cs.dropWhile fun c => !decide (c = ':')).tail).dropWhile (fun c => decide (c = '/')) else cs).takeWhile
    fun c => !decide (c ∈ ['/', '?', '#'])

theorem Den_authority (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.s "net:authority") (.s (String.ofList cs)) = some (.s (String.ofList (authority cs))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.authority]
  have pass := run2 hD (Den_after_colon hd (reg := reg) cs) (Den_unslashed hd _)
  have w := Texts.Den_contains hd.toTextDefs (reg := reg) (String.ofList cs) "://" (by simp; omega)
  rw [String.toList_ofList] at w
  have low := Letters.Den_lower hd.toCaseDefs (reg := reg) (String.ofList (before ':' cs))
  rw [String.toList_ofList] at low
  have pc := Den_before hd (reg := reg) ':' cs
  refine run2 hD (y := .s (String.ofList (if Texts.within cs "://".toList = true ∨ (before ':' cs).map Char.toLower ∈ WAYS then ((cs.dropWhile fun c => !decide (c = ':')).tail).dropWhile (fun c => decide (c = '/')) else cs))) ?_ (Den_until hd _)
  refine when hD _ (run2 hD (both hD (eId hd.base _) (const hD _ _)) w) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (Or.inl h)]; exact pass
  · have pc := Theta.Den_pieces hd.cut (reg := reg) ':' (String.ofList cs)
    rw [String.toList_ofList] at pc
    obtain ⟨ps, e⟩ := parts_first ':' cs
    rw [e] at pc
    have m := run4 hD (run2 hD (both hD (const hD (ch ':') _) (eId hd.base _)) pc) (one _ _) low (run2 hD (both hD (eId hd.base _) (const hD _ _)) (Texts.Den_text_in hd.toTextDefs ((before ':' cs).map Char.toLower) WAYS))
    refine when hD _ m (fun g => ?_) fun g => ?_
    · rw [ite_eq_left (Or.inr (of_decide_eq_true g))]; exact pass
    · rw [ite_eq_right (by rw [h]; rintro (x | x); cases x; exact of_decide_eq_false g x)]; exact eId hd.base _

omit hd in
/-- A host without its port: an address with colons stands between brackets, and what % marks in it is none of the address. -/
def unported (cs : List Char) : List Char := if cs.head? = some '[' then before '%' (before ']' cs.tail) else before ':' cs

theorem Den_unported (cs : List Char) (hl : cs.length < 2 ^ 62) : Den defs reg (.s "net:unported") (.s (String.ofList cs)) = some (.s (String.ofList (unported cs))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unported]
  have st := Theta.Den_starts hd.tests (reg := reg) (String.ofList cs) (String.singleton '[') (by simp; omega)
  rw [String.toList_ofList, Letters.single_list] at st
  have t := run2 hD (both hD (eId (reg := reg) hd.base (.s (String.ofList cs))) (const hD (ch '[') _)) st
  unfold unported
  refine when hD _ t (fun h => ?_) fun h => ?_
  · cases cs with
    | nil => cases h
    | cons c cs =>
      obtain rfl : '[' = c := by simpa using h
      rw [ite_eq_left (show ('[' :: cs).head? = some '[' from rfl), show ('[' :: cs).tail = cs from rfl]
      have tl := Numerals.Den_texttail hd.toNumDefs (reg := reg) (String.ofList ('[' :: cs)) '[' cs (by simp)
      have a := Den_before hd (reg := reg) ']' cs
      have b := Den_before hd (reg := reg) '%' (before ']' cs)
      have pa := Theta.Den_pieces hd.cut (reg := reg) ']' (String.ofList cs)
      have pb := Theta.Den_pieces hd.cut (reg := reg) '%' (String.ofList (before ']' cs))
      rw [String.toList_ofList] at pa pb
      obtain ⟨ps, e⟩ := parts_first ']' cs
      obtain ⟨qs, f⟩ := parts_first '%' (before ']' cs)
      rw [e] at pa; rw [f] at pb
      exact run5 hD tl (run2 hD (both hD (const hD (ch ']') _) (eId hd.base _)) pa) (one _ _) (run2 hD (both hD (const hD (ch '%') _) (eId hd.base _)) pb) (one _ _)
  · rw [ite_eq_right (by rintro e; cases cs with | nil => cases e | cons c cs => obtain rfl : c = '[' := Option.some.inj e; simp at h)]
    exact Den_before hd ':' cs

omit hd in
/-- What follows a percent sign: two hexadecimal digits for a character that prints, or else the sign itself. -/
def undone : List Char → List Char
  | a :: b :: cs => if 2 < dig a ∧ 0 < dig b ∧ 16 * dig a + dig b < 144 then Char.ofNat (16 * dig a + dig b - 17) :: cs else '%' :: a :: b :: cs
  | cs => '%' :: cs

theorem Den_undone (cs : List Char) : Den defs reg (.s "net:undone") (.s (String.ofList cs)) = some (.s (String.ofList (undone cs))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.undone]
  have c := Den_chs hd.toNumDefs (reg := reg) (String.ofList cs)
  rw [String.toList_ofList] at c
  have len : Den defs reg (.q #[.s "COMP", .s "length", .s "chars"]) (.s (String.ofList cs)) = some (.n cs.length) := by
    have := len_n hd.toDecDefs c
    rwa [List.length_map] at this
  have marked : ∀ (f x : V) (p : List Char), Den defs reg f x = some (.s (String.ofList p)) →
      Den defs reg (.q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s ""], .q #[.s "CONS", .q #[.s "CONST", .s "%"], f]]]) x = some (.s (String.ofList ('%' :: p))) := fun f x p h => by
    have := Texts.Den_write hd.toTextDefs (reg := reg) [['%'], p]
    rw [show [['%'], p].flatten = '%' :: p by simp] at this
    exact run2 hD (both hD (const hD _ _) (both hD (const hD (ch '%') _) h)) this
  refine when hD _ (lt_n hd.toDecDefs len (num hd.toDecDefs _ 2)) (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    have e : undone cs = '%' :: cs := by
      match cs, h with
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: cs, h => simp only [List.length_cons] at h; omega
    rw [e]; exact marked _ _ _ (eId hd.base _)
  · have h := of_decide_eq_false h
    match cs, h with
    | [], h => simp at h
    | [_], h => simp at h
    | a :: b :: cs, _ =>
      have dg := run2 hD c (Den_digits hd (a :: b :: cs))
      have d1 : Den defs reg (.q #[.s "COMP", .n 1, .s "net:digits", .s "chars"]) (.s (String.ofList (a :: b :: cs))) = some (.n (dig a)) := run3 hD c (Den_digits hd (a :: b :: cs)) (one _ _)
      have d2 : Den defs reg (.q #[.s "COMP", .n 2, .s "net:digits", .s "chars"]) (.s (String.ofList (a :: b :: cs))) = some (.n (dig b)) := run3 hD c (Den_digits hd (a :: b :: cs)) (two _ _ _)
      have rest := run2 hD (both hD (const hD (.s "") _) (run3 hD c (Den_tl_v hd.toDedupDefs (ch a) ((b :: cs).map ch)) (Den_tl_v hd.toDedupDefs (ch b) (cs.map ch)))) (Letters.Den_joined hd.toCaseDefs cs)
      have la := dig_le a
      have lb := dig_le b
      refine run2 hD (four hD d1 d2 rest (eId hd.base _)) ?_
      rw [show undone (a :: b :: cs) = if 2 < dig a ∧ 0 < dig b ∧ 16 * dig a + dig b < 144 then Char.ofNat (16 * dig a + dig b - 17) :: cs else '%' :: a :: b :: cs from rfl]
      generalize dig a = x at *
      generalize dig b = y at *
      have s1 := one (defs := defs) (reg := reg) (.n x) [.n y, .s (String.ofList cs), .s (String.ofList (a :: b :: cs))]
      have s2 := two (defs := defs) (reg := reg) (.n x) (.n y) [.s (String.ofList cs), .s (String.ofList (a :: b :: cs))]
      have s3 := third (defs := defs) (reg := reg) (.n x) (.n y) (.s (String.ofList cs)) [.s (String.ofList (a :: b :: cs))]
      have s4 := nth (defs := defs) (reg := reg) [.n x, .n y, .s (String.ofList cs), .s (String.ofList (a :: b :: cs))] 3 (by simp)
      have sum := add_n hd.toDecDefs (mul_n hd.toDecDefs (num hd.toDecDefs _ 16) s1 (by omega)) s2 (by omega)
      have t := Texts.andThen hd.toTextDefs (gt_n hd.toDecDefs s1 (num hd.toDecDefs _ 2)) fun _ => Texts.andThen hd.toTextDefs (gt_n hd.toDecDefs s2 (num hd.toDecDefs _ 0)) fun _ => lt_n hd.toDecDefs sum (num hd.toDecDefs _ 144)
      have e : (decide (2 < x) && (decide (0 < y) && decide (16 * x + y < 144))) = decide (2 < x ∧ 0 < y ∧ 16 * x + y < 144) := by rw [Bool.eq_iff_iff]; simp
      rw [e] at t
      refine when hD _ t (fun h => ?_) fun h => ?_
      · have h := of_decide_eq_true h
        rw [ite_eq_left h]
        have k := sub_n hd.toDecDefs sum (num hd.toDecDefs _ 17) (by omega) (by omega)
        have at_ := Texts.Den_ascii_at hd.toTextDefs (reg := reg) (16 * x + y - 17) (by omega)
        have w := Texts.Den_write hd.toTextDefs (reg := reg) [[Char.ofNat (16 * x + y - 17)], cs]
        rw [show [[Char.ofNat (16 * x + y - 17)], cs].flatten = Char.ofNat (16 * x + y - 17) :: cs by simp] at w
        exact run2 hD (both hD (const hD _ _) (both hD (run3 hD (both hD (Texts.Den_ascii hd.toTextDefs _) k) at_ (one _ _)) s3)) w
      · rw [ite_eq_right (of_decide_eq_false h)]; exact marked _ _ _ s4

omit hd in
/-- **A host as its percent signs mean it.** -/
def decoded (cs : List Char) : List Char := before '%' cs ++ ((parts '%' cs).tail.map undone).flatten

theorem Den_decoded (cs : List Char) : Den defs reg (.s "net:decoded") (.s (String.ofList cs)) = some (.s (String.ofList (decoded cs))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.decoded]
  have pc := Theta.Den_pieces hd.cut (reg := reg) '%' (String.ofList cs)
  rw [String.toList_ofList] at pc
  obtain ⟨ps, e⟩ := parts_first '%' cs
  rw [e] at pc
  unfold decoded
  rw [e, List.tail_cons]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "net:undone") (fun p => V.s (String.ofList p)) (fun p => V.s (String.ofList (undone p))) ps fun p _ => Den_undone hd p
  have w := Texts.Den_write hd.toTextDefs (reg := reg) (before '%' cs :: ps.map undone)
  rw [wv, List.map_cons, List.map_map, List.flatten_cons] at w
  have inner := both hD (one (reg := reg) (V.s (String.ofList (before '%' cs))) (ps.map fun p => V.s (String.ofList p))) (run2 hD (Den_tl_v hd.toDedupDefs _ _) al)
  exact run2 hD (both hD (const hD _ _) (run3 hD (run2 hD (both hD (const hD (ch '%') _) (eId hd.base _)) pc) inner (Den_apndl_v hd.toDedupDefs _ _))) w

omit hd in
theorem before_none (c : Char) (cs : List Char) (h : c ∉ cs) : before c cs = cs ∧ parts c cs = [cs] := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x cs ih =>
    have hx : ¬ x = c := fun e => h (by simp [e])
    obtain ⟨a, b⟩ := ih fun m => h (List.mem_cons_of_mem _ m)
    constructor
    · rw [before, List.takeWhile_cons_of_pos (by simp [hx])]; exact congrArg _ a
    · simp only [parts]; rw [ite_eq_right hx, b]

omit hd in
theorem decoded_none (cs : List Char) (h : '%' ∉ cs) : decoded cs = cs := by
  rw [decoded, (before_none '%' cs h).1, (before_none '%' cs h).2]; simp

omit hd in
/-- **The host that a URL asks**, as the URL Standard takes it out: without blanks, way, slashes, path, question, place, user and port. -/
def host (cs : List Char) : List Char := unported (decoded ((parts '@' (authority (cs.flatMap spaceOf))).getLast?.getD []))

omit hd in
theorem spaceOf_length (cs : List Char) : (cs.flatMap spaceOf).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have : (spaceOf c).length ≤ 1 := by unfold spaceOf; split; exact Nat.zero_le _; split <;> exact Nat.le_refl _
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

omit hd in
theorem authority_length (cs : List Char) : (authority cs).length ≤ cs.length := by
  unfold authority
  refine Nat.le_trans (List.takeWhile_sublist _).length_le ?_
  split
  · exact ((List.dropWhile_sublist _).trans ((List.tail_sublist _).trans (List.dropWhile_sublist _))).length_le
  · exact Nat.le_refl _

omit hd in
theorem decoded_length (cs : List Char) : (decoded cs).length ≤ cs.length := by
  have u : ∀ p, (undone p).length ≤ p.length + 1 := fun p => by
    unfold undone; split
    · split <;> simp only [List.length_cons] <;> omega
    · simp
  have j : ∀ cs : List Char, ((parts '%' cs).map fun p => p.length + 1).sum = cs.length + 1 := fun cs => by
    induction cs with
    | nil => rfl
    | cons x cs ih =>
      simp only [parts]
      split
      · rw [List.map_cons, List.sum_cons, ih, List.length_cons]; simp; omega
      · split
        · rename_i h; exact absurd h (Theta.parts_some _ _)
        · rename_i h; rw [h] at ih; simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  obtain ⟨ps, e⟩ := parts_first '%' cs
  have := j cs
  rw [e, List.map_cons, List.sum_cons] at this
  rw [decoded, e, List.tail_cons, List.length_append]
  have f : ((ps.map undone).flatten).length ≤ (ps.map fun p => p.length + 1).sum := by
    clear this e
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih => have := u p; simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]; omega
  omega

theorem Den_host (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.s "net:host") (.s (String.ofList cs)) = some (.s (String.ofList (host cs))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.host]
  have l1 := spaceOf_length cs
  have l2 := authority_length (cs.flatMap spaceOf)
  have au := Den_authority hd (reg := reg) (cs.flatMap spaceOf) (by omega)
  unfold host
  generalize authority (cs.flatMap spaceOf) = a at *
  have pc := Theta.Den_pieces hd.cut (reg := reg) '@' (String.ofList a)
  rw [String.toList_ofList] at pc
  have pc := run2 hD (both hD (const hD (ch '@') _) (eId hd.base _)) pc
  have ne := Theta.parts_some '@' a
  have short : ∀ p ∈ parts '@' a, p.length ≤ a.length := part_short '@' a
  generalize parts '@' a = ps at *
  cases ps with
  | nil => exact absurd rfl ne
  | cons p ps =>
    have r := Den_1r hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
    rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)).getLast (by simp) = V.s (String.ofList ((p :: ps).getLast (by simp))) from
      List.getLast_map (f := fun p => V.s (String.ofList p)) (l := p :: ps) (by simp)] at r
    have sz := short _ (List.getLast_mem (l := p :: ps) (by simp))
    rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some]
    generalize (p :: ps).getLast _ = z at *
    have dz := decoded_length z
    have d : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("text:contains"), S(A("CONS"), A("id"), K(A("%")))), A("net:decoded"), A("id"))) (.s (String.ofList z)) = some (.s (String.ofList (decoded z))) :=
      when hD _ (Den_has hd z '%' (by omega)) (fun _ => Den_decoded hd z) fun h => by rw [decoded_none z (of_decide_eq_false h)]; exact eId hd.base _
    exact run6 hD (Den_spaceless hd cs) au pc r d (Den_unported hd (decoded z) (by omega))

/-! ## The address that a text says, and the block it lies in -/

omit hd in
/-- **The address that a URL, a host or an address says**, in 128 bits: localhost is 127.0.0.1, and another name says none. -/
def said (cs : List Char) : List Nat :=
  let h := if address cs = [] then host cs else cs
  if (labels (h.map Char.toLower)).getLast? = some "localhost".toList then mapped (some 2130706433) else address h

theorem Den_isnone (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.q #[.s "COMP", .s "null", .s "net:address"]) (.s (String.ofList cs)) = some (Mu.tv (decide (address cs = []))) := by
  have n := Den_null_v hd.toDedupDefs (reg := reg) ((address cs).map fun b : Nat => V.n b)
  rw [List.isEmpty_map, show (address cs).isEmpty = decide (address cs = []) by cases address cs <;> rfl] at n
  exact run2 hd.toDecDefs (Den_address hd cs hl) n

omit hd in
theorem before_length (c : Char) (cs : List Char) : (before c cs).length ≤ cs.length := (List.takeWhile_sublist _).length_le

omit hd in
theorem host_length (cs : List Char) : (host cs).length ≤ cs.length := by
  have l1 := spaceOf_length cs
  have l2 := authority_length (cs.flatMap spaceOf)
  unfold host
  generalize authority (cs.flatMap spaceOf) = a at *
  have z : ((parts '@' a).getLast?.getD []).length ≤ a.length := by
    cases h : (parts '@' a).getLast? with
    | none => exact Nat.zero_le _
    | some p => exact part_short '@' a p (List.mem_of_getLast? h)
  have dz := decoded_length ((parts '@' a).getLast?.getD [])
  generalize decoded ((parts '@' a).getLast?.getD []) = d at *
  have : (unported d).length ≤ d.length := by
    unfold unported
    split
    · have a := before_length '%' (before ']' d.tail)
      have b := before_length ']' d.tail
      have c : d.tail.length ≤ d.length := (List.tail_sublist d).length_le
      omega
    · exact before_length _ _
  omega

theorem Den_said (cs : List Char) (hl : cs.length < 2 ^ 59) : Den defs reg (.s "net:said") (.s (String.ofList cs)) = some (bv (said cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.said]
  have hh := host_length cs
  refine run2 hD (y := .s (String.ofList (if address cs = [] then host cs else cs))) ?_ ?_
  · refine when hD _ (Den_isnone hd cs hl) (fun h => ?_) fun h => ?_
    · rw [ite_eq_left (of_decide_eq_true h)]; exact Den_host hd cs hl
    · rw [ite_eq_right (of_decide_eq_false h)]; exact eId hd.base _
  unfold said
  simp only
  have small : (if address cs = [] then host cs else cs).length < 2 ^ 59 := by split <;> omega
  generalize (if address cs = [] then host cs else cs) = h at *
  have low := Letters.Den_lower hd.toCaseDefs (reg := reg) (String.ofList h)
  rw [String.toList_ofList] at low
  have lb := Den_labels hd (reg := reg) (h.map Char.toLower)
  have ne := labels_some (h.map Char.toLower)
  generalize labels (h.map Char.toLower) = ps at *
  cases ps with
  | nil => simp at ne
  | cons p ps =>
    have r := Den_1r hd.toDedupDefs (reg := reg) (V.s (String.ofList p)) (ps.map fun p => V.s (String.ofList p))
    rw [show (V.s (String.ofList p) :: ps.map fun p => V.s (String.ofList p)).getLast (by simp) = V.s (String.ofList ((p :: ps).getLast (by simp))) from
      List.getLast_map (f := fun p => V.s (String.ofList p)) (l := p :: ps) (by simp)] at r
    have q := run2 hD (both hD (run3 hD low lb r) (const hD (.s (String.ofList "localhost".toList)) _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [Texts.veq_text] at q
    rw [List.getLast?_eq_some_getLast (by simp)]
    refine when hD _ q (fun e => ?_) fun e => ?_
    · rw [ite_eq_left (by rw [of_decide_eq_true e])]
      exact run2 hD (const hD _ _) (Den_mapped hd (some 2130706433) fun n h => by cases h; decide)
    · rw [ite_eq_right (fun x => of_decide_eq_false e (Option.some.inj x))]; exact Den_address hd h small

end
end Core.Addresses
