import LambdaHost.Core.NumberValues
import LambdaHost.Core.Ends
/-
WHAT LAMBDA/BASE DOES WITH A TEXT'S CHARACTERS. A letter in the other case (chardown, charup), a text in small letters
(strdown), a text without what it starts with (strip_prefix), a text as HTML holds it (escape_html) and as the last part of an
address (slug), and the places of a sequence (theta:nth, theta:last, theta:butlast, rotl, rotr).
-/
namespace Core.Letters
DEFS_OF("../../../../lambda/base", "charislow", "charup:pairs", "charup", "strip_prefix", "escape_html:esc",
  "escape_html", "or:boolp", "or", "rotl", "rotr", "theta:nth", "theta:last", "theta:butlast", "slug:alnum",
  "slug:step", "slug:trimlead", "slug");
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 both three four five single const when one two third nth)
open Core.Numerals (NumDefs ch chs)

/-- A letter in small letters, and a text in them. -/
structure CaseDefs (defs : Defs) : Prop extends NumDefs defs where
  tests : Theta.EndDefs defs
  isup : defs["charisup"]? = some L.«charisup»
  picked : defs["charmap:pick"]? = some L.«charmap:pick»
  downs : defs["chardown:pairs"]? = some L.«chardown:pairs»
  small : defs["chardown"]? = some L.«chardown»
  lower : defs["strdown"]? = some L.«strdown»

/-- What lambda/base does with a letter, a text and a sequence besides. -/
structure LetterDefs (defs : Defs) : Prop extends CaseDefs defs where
  islow : defs["charislow"]? = some L.«charislow»
  ups : defs["charup:pairs"]? = some L.«charup:pairs»
  capital : defs["charup"]? = some L.«charup»
  strip : defs["strip_prefix"]? = some L.«strip_prefix»
  html1 : defs["escape_html:esc"]? = some L.«escape_html:esc»
  html : defs["escape_html"]? = some L.«escape_html»
  boolp : defs["or:boolp"]? = some L.«or:boolp»
  or_ : defs["or"]? = some L.«or»
  rotl : defs["rotl"]? = some L.«rotl»
  rotr : defs["rotr"]? = some L.«rotr»
  at_ : defs["theta:nth"]? = some L.«theta:nth»
  final : defs["theta:last"]? = some L.«theta:last»
  butlast : defs["theta:butlast"]? = some L.«theta:butlast»
  alnum : defs["slug:alnum"]? = some L.«slug:alnum»
  step : defs["slug:step"]? = some L.«slug:step»
  trimlead : defs["slug:trimlead"]? = some L.«slug:trimlead»
  slug : defs["slug"]? = some L.«slug»

section
variable {defs : Defs} {reg : Reg} (hd : CaseDefs defs)
include hd

/-! ## Letters -/

omit hd in
theorem single_list (c : Char) : (String.singleton c).toList = [c] := by simp

/-- Whether a character stands between two others, asked of it as a text. -/
theorem Den_between (c a b : Char) :
    Den defs reg (.q #[.s "COND", .q #[.s "COMP", .s "null", .s "chars"], .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "and", .q #[.s "CONS",
      .q #[.s "COMP", .s "ge", .q #[.s "CONS", .q #[.s "COMP", .n 1, .s "chars"], .q #[.s "CONST", ch a]]],
      .q #[.s "COMP", .s "le", .q #[.s "CONS", .q #[.s "COMP", .n 1, .s "chars"], .q #[.s "CONST", ch b]]]]]]) (ch c) =
      some (Mu.tv (decide (a ≤ c) && decide (c ≤ b))) := by
  have hD := hd.toDecDefs
  have hc := Numerals.Den_chs hd.toNumDefs (reg := reg) (String.singleton c)
  rw [single_list] at hc
  have h1 := run2 hD hc (Numerals.Den_first c [])
  refine when hD false (run2 hD hc (Den_null_v hd.toDedupDefs [ch c])) (fun b => absurd b (by decide)) fun _ => ?_
  have hge := run2 hD (both hD h1 (const hD (ch a) _)) (Numerals.Den_ge_s hd.toNumDefs _ _)
  have hle := run2 hD (both hD h1 (const hD (ch b) _)) (Den_le_s hd.toDedupDefs _ _)
  rw [Numerals.ge_single] at hge
  rw [Numerals.le_single] at hle
  exact run2 hD (both hD hge hle) (Den_and_v hd.toDedupDefs _ _)

omit hd in
theorem upper_by (c : Char) : (decide ('A' ≤ c) && decide (c ≤ 'Z')) = c.isUpper := by simp [Char.isUpper, Char.le_def]
omit hd in
theorem lower_by (c : Char) : (decide ('a' ≤ c) && decide (c ≤ 'z')) = c.isLower := by simp [Char.isLower, Char.le_def]

theorem Den_isup (c : Char) : Den defs reg (.s "charisup") (ch c) = some (Mu.tv c.isUpper) := by
  rw [Den_def defs reg hd.isup, ← upper_by]; exact Den_between hd c 'A' 'Z'


omit hd in
def LETTERS : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
def letters : List Char := "abcdefghijklmnopqrstuvwxyz".toList

/-- The character that stands beside c in two runs of them. -/
theorem Den_beside (c r : Char) (xs ys : List Char)
    (hf : ((xs.zip ys).map fun p => if c = p.1 then [p.2] else []).flatten = [r]) {pairs : V}
    (hp : ∀ x, Den defs reg pairs x = some (.q ((xs.zip ys).map fun p => V.q #[ch p.1, ch p.2]).toArray)) :
    Den defs reg (.q #[.s "COMP", .n 1, .s "theta:flatten", .q #[.s "ALPHA", .s "charmap:pick"], .s "distl", .q #[.s "CONS", .q #[.s "COMP", .n 1, .s "chars"], pairs]]) (ch c) = some (ch r) := by
  have hD := hd.toDecDefs
  have hc := Numerals.Den_chs hd.toNumDefs (reg := reg) (String.singleton c)
  rw [single_list] at hc
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "charmap:pick") (fun p : Char × Char => V.q #[ch c, .q #[ch p.1, ch p.2]])
    (fun p => V.q (if c = p.1 then [ch p.2] else []).toArray) (xs.zip ys) fun p _ => by
      rw [Den_def defs reg hd.picked]
      have t2 := two (defs := defs) (reg := reg) (ch c) (.q #[ch p.1, ch p.2]) []
      have q := run2 hD (both hD (one (reg := reg) (ch c) [.q #[ch p.1, ch p.2]]) (run2 hD t2 (one _ [_]))) (Den_eq_v hd.toDedupDefs _ _)
      rw [show ch c = .s (String.singleton c) from rfl, show ch p.1 = .s (String.singleton p.1) from rfl, Numerals.veq_ch] at q
      refine when hD _ q (fun b => ?_) fun b => ?_
      · rw [ite_eq_left (of_decide_eq_true b)]; exact single hD (run2 hD t2 (two _ _ []))
      · rw [ite_eq_right (of_decide_eq_false b)]; exact const hD _ _
  have fl := Den_flatten hd.toBaseDefs (reg := reg) ((xs.zip ys).map fun p => if c = p.1 then [ch p.2] else [])
  rw [List.map_map] at fl
  have e : ((xs.zip ys).map fun p => if c = p.1 then [ch p.2] else []).flatten = [ch r] := by
    have := congrArg (List.map ch) hf
    rw [List.map_flatten, List.map_map] at this
    rw [← show List.map ch [r] = [ch r] from rfl, ← this]
    congr 2; funext p; simp only [Function.comp_apply]; split <;> rfl
  rw [e] at fl
  have di := Den_distl_v hd.toDedupDefs (reg := reg) (ch c) ((xs.zip ys).map fun p => V.q #[ch p.1, ch p.2])
  rw [List.map_map] at di
  exact run5 hD (both hD (run2 hD hc (Numerals.Den_first c [])) (hp _)) di al fl (one _ [])

omit hd in
theorem cases_up (P : Char → Prop) (h : ∀ n < 26, P (Char.ofNat (65 + n))) (c : Char) (hc : c.isUpper = true) : P c := by
  have b : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
    have hc := of_decide_eq_true hc
    exact ⟨UInt32.le_iff_toNat_le.mp hc.1, UInt32.le_iff_toNat_le.mp hc.2⟩
  have := h (c.toNat - 65) (by omega)
  rwa [show 65 + (c.toNat - 65) = c.toNat by omega, Char.ofNat_toNat] at this
omit hd in
theorem cases_low (P : Char → Prop) (h : ∀ n < 26, P (Char.ofNat (97 + n))) (c : Char) (hc : c.isLower = true) : P c := by
  have b : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
    simp only [Char.isLower, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨UInt32.le_iff_toNat_le.mp hc.1, UInt32.le_iff_toNat_le.mp hc.2⟩
  have := h (c.toNat - 97) (by omega)
  rwa [show 97 + (c.toNat - 97) = c.toNat by omega, Char.ofNat_toNat] at this

theorem Den_pairs (a b : String) (h : a.toList.length = b.toList.length) (x : V) :
    Den defs reg (.q #[.s "COMP", .s "trans", .q #[.s "CONS", .q #[.s "COMP", .s "chars", .q #[.s "CONST", .s a]], .q #[.s "COMP", .s "chars", .q #[.s "CONST", .s b]]]]) x =
      some (.q ((a.toList.zip b.toList).map fun p => V.q #[ch p.1, ch p.2]).toArray) := by
  have hD := hd.toDecDefs
  have t := Den_trans2 hd.toDedupDefs (reg := reg) (a.toList.map ch) (b.toList.map ch) (by simpa using h)
  rw [List.zip_map, List.map_map] at t
  exact run2 hD (both hD (run2 hD (const hD _ _) (Numerals.Den_chs hd.toNumDefs a)) (run2 hD (const hD _ _) (Numerals.Den_chs hd.toNumDefs b))) t

omit hd in
theorem low_as_is (c : Char) (h : c.isUpper = false) : c.toLower = c := by
  have h := of_decide_eq_false h
  unfold Char.toLower; split
  · next g => exact absurd g h
  · rfl
omit hd in
theorem capital_as_is (c : Char) (h : c.isLower = false) : c.toUpper = c := by
  unfold Char.toUpper; split
  · next g => simp only [Char.isLower, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h; exact absurd h (by simp only [not_or, Decidable.not_not]; exact g)
  · rfl

/-- chardown: a capital letter as a small one, and any other character as it is. -/
theorem Den_down (c : Char) : Den defs reg (.s "chardown") (ch c) = some (ch c.toLower) := by
  rw [Den_def defs reg hd.small]
  refine when hd.toDecDefs _ (Den_isup hd c) (fun h => ?_) fun h => ?_
  · refine Den_beside hd c c.toLower LETTERS letters ?_ fun x => by
      rw [Den_def defs reg hd.downs]; exact Den_pairs hd _ _ (by decide) x
    exact cases_up (fun c => ((LETTERS.zip letters).map fun p => if c = p.1 then [p.2] else []).flatten = [c.toLower]) (by decide) c h
  · rw [eId hd.base, low_as_is c h]

/-- implode, of characters with nothing between them: the text of them. -/
theorem Den_joined (l : List Char) : Den defs reg (.s "implode") (.q #[.s "", chs l]) = some (.s (String.ofList l)) := by
  have := Theta.Den_implode_run hd.toDedupDefs (reg := reg) l
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some] at this
  exact this

/-- A text of what each of a text's characters becomes. -/
theorem Den_by_character {f : V} {g : Char → List Char} (h : ∀ c, Den defs reg f (ch c) = some (.s (String.ofList (g c)))) (t : String) :
    Den defs reg (.q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s ""], .q #[.s "ALPHA", f]], .s "chars"]) (.s t) = some (.s (String.ofList (t.toList.flatMap g))) := by
  have hD := hd.toDecDefs
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) f ch (fun c => V.s (String.ofList (g c))) t.toList fun c _ => h c
  refine run3 hD (Numerals.Den_chs hd.toNumDefs t) (both hD (const hD _ _) al) ((Den_implode hd.toDedupDefs "" _ (by simp [isAtomV])).trans ?_)
  refine congrArg (fun s => some (V.s s)) (String.toList_injective ?_)
  rw [String.toList_intercalate]
  show List.intercalate [] _ = _
  rw [Nested.intercalate_nil, List.flatMap_def, String.toList_ofList, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp [txt]

/-- strdown: a text in small letters. -/
theorem Den_lower (t : String) : Den defs reg (.s "strdown") (.s t) = some (.s (String.ofList (t.toList.map Char.toLower))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.lower]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "chardown") ch (fun c => ch c.toLower) t.toList fun c _ => Den_down hd c
  rw [show (t.toList.map fun c => ch c.toLower) = (t.toList.map Char.toLower).map ch by rw [List.map_map]; rfl] at al
  exact run2 hD (both hD (const hD _ _) (run2 hD (Numerals.Den_chs hd.toNumDefs t) al)) (Den_joined hd _)

theorem Den_is (c d : Char) : Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "id", .q #[.s "CONST", ch d]]]) (ch c) = some (Mu.tv (decide (c = d))) := by
  have q := run2 hd.toDecDefs (both hd.toDecDefs (eId hd.base _) (const hd.toDecDefs (reg := reg) (ch d) (ch c))) (Den_eq_v hd.toDedupDefs _ _)
  rwa [show veq (ch c) (ch d) = decide (c = d) from Numerals.veq_ch c d] at q

omit hd in
theorem after (hd : CaseDefs defs) {f g x y : V} (h : Den defs reg g x = some y) : Den defs reg (.q #[.s "COMP", f, g]) x = Den defs reg f y := by
  have := eC hd.base (reg := reg) [f, g] x
  simpa [compL, h] using this

end

section
variable {defs : Defs} {reg : Reg} (hd : LetterDefs defs)
include hd

theorem Den_islow (c : Char) : Den defs reg (.s "charislow") (ch c) = some (Mu.tv c.isLower) := by
  rw [Den_def defs reg hd.islow, ← lower_by]; exact Den_between hd.toCaseDefs c 'a' 'z'

/-- charup: a small letter as a capital. -/
theorem Den_up (c : Char) : Den defs reg (.s "charup") (ch c) = some (ch c.toUpper) := by
  rw [Den_def defs reg hd.capital]
  refine when hd.toDecDefs _ (Den_islow hd c) (fun h => ?_) fun h => ?_
  · refine Den_beside hd.toCaseDefs c c.toUpper letters LETTERS ?_ fun x => by
      rw [Den_def defs reg hd.ups]; exact Den_pairs hd.toCaseDefs _ _ (by decide) x
    exact cases_low (fun c => ((letters.zip LETTERS).map fun p => if c = p.1 then [p.2] else []).flatten = [c.toUpper]) (by decide) c h
  · rw [eId hd.base, capital_as_is c h]

/-- strip_prefix: a text without what it starts with, and as it is where it starts otherwise. -/
theorem Den_strip (p t : String) (ht : t.toList.length < 2 ^ 62) :
    Den defs reg (.s "strip_prefix") (.q #[.s p, .s t]) = some (.s (if p.toList.isPrefixOf t.toList then String.ofList (t.toList.drop p.toList.length) else t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.strip]
  have s1 := one (defs := defs) (reg := reg) (.s p) [.s t]
  have s2 := two (defs := defs) (reg := reg) (.s p) (.s t) []
  refine when hD _ (run2 hD (both hD s2 s1) (Theta.Den_starts hd.tests t p (by omega))) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]
    have le := (List.isPrefixOf_iff_prefix.mp h).length_le
    have len := Den_length_v hd.toDedupDefs (reg := reg) (p.toList.map ch)
    rw [List.length_map] at len
    have dr := Den_drop hd.toDedupDefs (reg := reg) (t.toList.map ch) p.toList.length (by simpa using le) (by simp only [List.length_map]; omega)
    rw [← List.map_drop] at dr
    exact run2 hD (both hD (const hD _ _) (run2 hD (both hD (run2 hD s2 (Numerals.Den_chs hd.toNumDefs t)) (run3 hD s1 (Numerals.Den_chs hd.toNumDefs p) len)) dr)) (Den_joined hd.toCaseDefs _)
  · rw [ite_eq_right (by rw [h]; decide)]; exact s2

/-! ## What HTML holds -/

omit hd in
/-- A character as HTML writes it in a text or between quotes: the four that it marks something with by their names. -/
def htmlOf (c : Char) : List Char :=
  if c = '&' then "&amp;".toList else if c = '<' then "&lt;".toList else if c = '>' then "&gt;".toList else if c = '"' then "&quot;".toList else [c]

theorem Den_htmlesc (c : Char) : Den defs reg (.s "escape_html:esc") (ch c) = some (.s (String.ofList (htmlOf c))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.html1]
  unfold htmlOf
  refine when hD _ (Den_is hd.toCaseDefs c '&') (fun h => ?_) fun h => when hD _ (Den_is hd.toCaseDefs c '<') (fun h2 => ?_) fun h2 => when hD _ (Den_is hd.toCaseDefs c '>') (fun h3 => ?_) fun h3 =>
    when hD _ (Den_is hd.toCaseDefs c '"') (fun h4 => ?_) fun h4 => ?_ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  · rw [ite_eq_left h]; exact const hD _ _
  · rw [ite_eq_right h, ite_eq_left h2]; exact const hD _ _
  · rw [ite_eq_right h, ite_eq_right h2, ite_eq_left h3]; exact const hD _ _
  · rw [ite_eq_right h, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; exact const hD _ _
  · rw [ite_eq_right h, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, eId hd.base]
    exact congrArg (fun s => some (V.s s)) (String.toList_injective (by simp))

theorem Den_html (t : String) : Den defs reg (.s "escape_html") (.s t) = some (.s (String.ofList (t.toList.flatMap htmlOf))) := by
  rw [Den_def defs reg hd.html]; exact Den_by_character hd.toCaseDefs (Den_htmlesc hd) t

omit hd in
/-- What escape_html writes holds none of the characters that would end a text or a quoted attribute. -/
theorem html_safe (t : List Char) : ∀ c ∈ t.flatMap htmlOf, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' := by
  intro c hc
  obtain ⟨a, -, h⟩ := List.mem_flatMap.mp hc
  unfold htmlOf at h
  clear hc
  repeat' split at h
  all_goals first
    | (revert h; revert c; decide)
    | (simp only [List.mem_singleton] at h; subst h; exact ⟨by assumption, by assumption, by assumption⟩)

/-! ## Places of a sequence -/

/-- theta:nth: the element at a place counted from 0, and none past the end. -/
theorem Den_nth (l : List V) (k : Nat) (hk : k < 2 ^ 62) : Den defs reg (.s "theta:nth") (.q #[.q l.toArray, .n k]) = l[k]? := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.at_]
  have s1 := one (defs := defs) (reg := reg) (.q l.toArray) [.n (k : Nat)]
  have s2 := two (defs := defs) (reg := reg) (.q l.toArray) (.n (k : Nat)) []
  have p := run2 hD (both hD s2 (const hD (.n 1) _)) (Den_plus hd.toDedupDefs (k : Nat) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  refine (after hd.toCaseDefs (both hD p s1)).trans ?_
  rw [Den_apply_v hd.toDedupDefs]
  by_cases h : k < l.length
  · rw [List.getElem?_eq_getElem h]; exact nth l k h
  · rw [List.getElem?_eq_none (by omega), eN]; simp [select]; rw [ite_eq_left (by omega)]; rfl

/-- theta:last: the last element, and a question mark of an empty sequence. -/
theorem Den_last (l : List V) : Den defs reg (.s "theta:last") (.q l.toArray) = some (l.getLast?.getD (.s "?")) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.final]
  have test : ∀ (a : V) (l : List V), Den defs reg (.q #[.s "COMP", .s "not", .s "null", .n 2]) (.q #[a, .q l.toArray]) = some (Mu.tv !l.isEmpty) := fun a l =>
    run3 hD (two a (.q l.toArray) []) (Den_null_v hd.toDedupDefs l) (Den_not_v hd.toDedupDefs _)
  refine run3 hD (both hD (const hD (.s "?") _) (eId hd.base _)) (y := .q #[.s "?", .q l.toArray]) (z := .q #[l.getLast?.getD (.s "?"), .q #[]]) ?_ (one _ [_])
  generalize V.s "?" = a
  induction l generalizing a with
  | nil => exact W_stop hd.while_ (test a []) rfl
  | cons x l ih =>
    have s2 := two (defs := defs) (reg := reg) a (.q (x :: l).toArray) []
    rw [W_step hd.while_ (test a (x :: l)) rfl (both hD (run2 hD s2 (one x l)) (run2 hD s2 (Den_tl_v hd.toDedupDefs x l))), ih x]
    cases l with
    | nil => rfl
    | cons y l => rw [List.getLast?_cons_cons]; simp [List.getLast?_cons]

/-- theta:butlast: all but the last. -/
theorem Den_butlast (x : V) (l : List V) : Den defs reg (.s "theta:butlast") (.q (x :: l).toArray) = some (.q (x :: l).dropLast.toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.butlast]
  suffices ∀ (l : List V) (x : V) (a : List V), Den defs reg _ (.q #[.q a.toArray, .q (x :: l).toArray]) = some (.q #[.q (a ++ (x :: l).dropLast).toArray, .q #[(x :: l).getLast (by simp)]]) from
    run3 hD (both hD (const hD (.q #[]) _) (eId hd.base _)) (this l x []) (one _ [_])
  have test : ∀ (a x : V) (l : List V), Den defs reg (.q #[.s "COMP", .s "not", .s "null", .q #[.s "COMP", .s "tl", .n 2]]) (.q #[a, .q (x :: l).toArray]) = some (Mu.tv !l.isEmpty) := fun a x l =>
    run3 hD (run2 hD (two a (.q (x :: l).toArray) []) (Den_tl_v hd.toDedupDefs x l)) (Den_null_v hd.toDedupDefs l) (Den_not_v hd.toDedupDefs _)
  intro l
  induction l with
  | nil => intro x a; rw [W_stop hd.while_ (test _ x []) rfl]; simp
  | cons y l ih =>
    intro x a
    have s2 := two (defs := defs) (reg := reg) (.q a.toArray) (.q (x :: y :: l).toArray) []
    rw [W_step hd.while_ (test _ x (y :: l)) rfl (both hD (run2 hD (both hD (one _ [_]) (run2 hD s2 (one x _))) (Den_apndr' hd.toDedupDefs a x)) (run2 hD s2 (Den_tl_v hd.toDedupDefs x _))), ih y (a ++ [x])]
    simp

/-- rotl and rotr: the first element behind the others, and the last before them. -/
theorem Den_rotl (x : V) (l : List V) : Den defs reg (.s "rotl") (.q (x :: l).toArray) = some (.q (l ++ [x]).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.rotl]
  have t := Den_tl_v hd.toDedupDefs (reg := reg) x l
  refine when hD false (Den_null_v hd.toDedupDefs (x :: l)) (fun z => absurd z (by decide)) fun _ => when hD _ (run2 hD t (Den_null_v hd.toDedupDefs l)) (fun h => ?_) fun _ => ?_
  · obtain rfl : l = [] := by simpa using h
    exact eId hd.base _
  · exact run2 hD (both hD t (one x l)) (Den_apndr' hd.toDedupDefs l x)
theorem Den_rotr (x : V) (l : List V) : Den defs reg (.s "rotr") (.q (l ++ [x]).toArray) = some (.q (x :: l).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.rotr]
  cases l with
  | nil => exact when hD false (Den_null_v hd.toDedupDefs [x]) (fun z => absurd z (by decide)) fun _ => when hD true (run2 hD (Den_tl_v hd.toDedupDefs x []) (Den_null_v hd.toDedupDefs [])) (fun _ => eId hd.base _) fun z => absurd z (by decide)
  | cons y l =>
    rw [List.cons_append]
    have r := Den_1r hd.toDedupDefs (reg := reg) y (l ++ [x])
    have s := Den_tlr_v hd.toDedupDefs (reg := reg) y (l ++ [x])
    have e : (y :: (l ++ [x])).getLast (List.cons_ne_nil _ _) = x := List.getLast_concat (l := y :: l)
    have e2 : (y :: (l ++ [x])).dropLast = y :: l := by rw [← List.cons_append, List.dropLast_concat]
    rw [e] at r; rw [e2] at s
    refine when hD false (Den_null_v hd.toDedupDefs _) (fun z => absurd z (by decide)) fun _ => when hD false ?_ (fun z => absurd z (by decide)) fun _ => ?_
    · have := run2 hD (Den_tl_v hd.toDedupDefs (reg := reg) y (l ++ [x])) (Den_null_v hd.toDedupDefs (l ++ [x]))
      rwa [show (l ++ [x]).isEmpty = false by simp] at this
    · exact run2 hD (both hD r s) (Den_apndl_v hd.toDedupDefs _ _)

/-! ## The last part of an address -/

omit hd in
/-- Whether a character stands in a slug as it is. -/
def plainly (c : Char) : Bool := c.isUpper || (c.isLower || c.isDigit)

theorem Den_alnum (c : Char) : Den defs reg (.s "slug:alnum") (ch c) = some (Mu.tv (plainly c)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.alnum]
  unfold plainly
  refine when hD _ (Den_isup hd.toCaseDefs c) (fun h => by rw [h]; exact const hD _ _) fun h => when hD _ (Den_islow hd c) (fun g => by rw [h, g]; exact const hD _ _) fun g => ?_
  rw [h, g]; exact Numerals.Den_isdigit hd.toNumDefs c

omit hd in
/-- A character before a slug: a run of others becomes one low line. -/
def slugOn (c : Char) (acc : List Char) : List Char :=
  if plainly c then c :: acc else if acc = [] then [] else if acc.head? = some '_' then acc else '_' :: acc

theorem Den_slugstep (c : Char) (acc : List Char) : Den defs reg (.s "slug:step") (.q #[ch c, chs acc]) = some (chs (slugOn c acc)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.step]
  have s2 := two (defs := defs) (reg := reg) (ch c) (chs acc) []
  have n := run2 hD s2 (Den_null_v hd.toDedupDefs (acc.map ch))
  rw [List.isEmpty_map] at n
  unfold slugOn
  refine when hD _ (run2 hD (one (ch c) [chs acc]) (Den_alnum hd c)) (fun h => ?_) fun h => when hD _ n (fun g => ?_) fun g => ?_
  · rw [ite_eq_left h]; exact Den_apndl_v hd.toDedupDefs _ _
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_left (by simpa using g)]
    obtain rfl : acc = [] := by simpa using g
    exact s2
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by simpa using g)]
    cases acc with
    | nil => cases g
    | cons d acc =>
      refine when hD _ (run2 hD (both hD (run2 hD s2 (one _ _)) (const hD (ch '_') _)) (Den_eq_v hd.toDedupDefs _ _)) (fun e => ?_) fun e => ?_
      · rw [show veq (ch d) (ch '_') = decide (d = '_') from Numerals.veq_ch d '_'] at e
        rw [ite_eq_left (by simpa using e)]; exact s2
      · rw [show veq (ch d) (ch '_') = decide (d = '_') from Numerals.veq_ch d '_'] at e
        rw [ite_eq_right (by simpa using e)]; exact run2 hD (both hD (const hD (ch '_') _) s2) (Den_apndl_v hd.toDedupDefs _ _)

omit hd in
/-- A character before the first of some runs. -/
def onFirst (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | r :: rs => (c :: r) :: rs

/-- The runs of letters and digits in a text. -/
def runs : List Char → List (List Char)
  | [] => []
  | c :: cs => if plainly c then (if cs.head?.any plainly then onFirst c (runs cs) else [c] :: runs cs) else runs cs

omit hd in
theorem runs_plain : ∀ cs : List Char, ∀ r ∈ runs cs, r ≠ [] ∧ ∀ c ∈ r, plainly c = true
  | [], r, h => by simp [runs] at h
  | c :: cs, r, h => by
    have ih := runs_plain cs
    rw [runs] at h
    split at h
    · rename_i hc
      have single : ∀ x ∈ [c], plainly x = true := by simpa using hc
      split at h
      · cases hq : runs cs with
        | nil => rw [hq] at h; obtain rfl : r = [c] := by simpa [onFirst] using h
                 exact ⟨by simp, single⟩
        | cons q qs =>
          rw [hq] at h
          rcases List.mem_cons.mp h with rfl | h
          · refine ⟨by simp, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hc
            · exact (ih q (by rw [hq]; simp)).2 x hx
          · exact ih r (by rw [hq]; simp [h])
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨by simp, single⟩
        · exact ih r h
    · exact ih r h

omit hd in
/-- The runs with one low line between each two, and one before them where the text opens with another character. -/
theorem slug_runs : ∀ cs : List Char, cs.foldr slugOn [] = (if runs cs ≠ [] ∧ cs.head?.any plainly = false then ['_'] else []) ++ ['_'].intercalate (runs cs)
  | [] => rfl
  | c :: cs => by
    have ih := slug_runs cs
    rw [List.foldr_cons, ih, slugOn]
    by_cases hc : plainly c = true
    · rw [ite_eq_left hc]
      have hh : (c :: cs).head?.any plainly = true := by simpa using hc
      simp only [hh, Bool.true_eq_false, and_false, ite_false, List.nil_append]
      rw [runs, ite_eq_left hc]
      by_cases hp : cs.head?.any plainly = true
      · simp only [hp, Bool.true_eq_false, and_false, ite_false, ite_true, List.nil_append]
        cases runs cs with
        | nil => rfl
        | cons r rs => cases rs <;> simp [List.intercalate, onFirst]
      · rw [ite_eq_right hp]
        have hp := Bool.eq_false_iff.mpr hp
        cases runs cs with
        | nil => simp [List.intercalate]
        | cons r rs => simp [List.intercalate, hp]
    · have hc := Bool.eq_false_iff.mpr hc
      have e : runs (c :: cs) = runs cs := by rw [runs, ite_eq_right (by rw [hc]; decide)]
      rw [ite_eq_right (by rw [hc]; decide), e]
      have hh : (c :: cs).head?.any plainly = false := by simpa using hc
      rw [hh]
      cases hr : runs cs with
      | nil => simp [List.intercalate]
      | cons r rs =>
        obtain ⟨r1, r2⟩ := runs_plain cs r (by rw [hr]; simp)
        cases r with
        | nil => exact absurd rfl r1
        | cons x r =>
          have hx : x ≠ '_' := fun z => by have := r2 x (by simp); rw [z] at this; revert this; decide
          have first : ∃ q, ['_'].intercalate ((x :: r) :: rs) = x :: q := by cases rs <;> exact ⟨_, rfl⟩
          obtain ⟨q, hq⟩ := first
          rw [hq]
          by_cases hp : cs.head?.any plainly = false
          · simp [hp]
          · simp [hp, hx]

/-- **slug: a text as a part of an address**: its runs of letters and digits, one low line between each two. -/
theorem Den_slug (t : String) : Den defs reg (.s "slug") (.s t) = some (.s (String.ofList (['_'].intercalate (runs t.toList)))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.slug]
  generalize hcs : t.toList = cs
  have c0 := Numerals.Den_chs hd.toNumDefs (reg := reg) t
  rw [hcs] at c0
  have fold : ∀ cs : List Char, insL (Den defs reg) (.s "slug:step") (cs.map ch ++ [.q #[]]) = some (chs (cs.foldr slugOn [])) := fun cs => by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨z, zs, hz⟩ : ∃ z zs, cs.map ch ++ [V.q #[]] = z :: zs := by cases cs <;> exact ⟨_, _, rfl⟩
      rw [List.map_cons, List.cons_append, hz, insL, ← hz, ih, Option.bind_some]
      exact Den_slugstep hd c _
  have ins := (Den_insert defs reg hd.insert (.s "slug:step") _).trans (fold cs)
  have app := Den_append_phi hd.toBaseDefs (reg := reg) (cs.map ch)
  refine run2 hD (both hD (const hD _ _) (run4 hD c0 app ins (?_ : _ = some (chs (['_'].intercalate (runs cs)))))) (Den_joined hd.toCaseDefs _)
  rw [Den_def defs reg hd.trimlead, slug_runs]
  have clean : ∀ c, (['_'].intercalate (runs cs)).head? = some c → c ≠ '_' := fun c h z => by
    cases hr : runs cs with
    | nil => rw [hr] at h; cases h
    | cons r rs =>
      obtain ⟨r1, r2⟩ := runs_plain cs r (by rw [hr]; simp)
      cases r with
      | nil => exact absurd rfl r1
      | cons x r =>
        have : x = c := by rw [hr] at h; cases rs <;> simpa [List.intercalate] using h
        have := r2 x (by simp)
        subst z; subst this; revert this; decide
  generalize ['_'].intercalate (runs cs) = q at clean
  have n := fun l : List Char => Den_null_v hd.toDedupDefs (reg := reg) (l.map ch)
  split
  · have q1 := run2 hD (both hD (one (reg := reg) (ch '_') (q.map ch)) (const hD (ch '_') _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [show veq (ch '_') (ch '_') = true from (veq_iff _ _).mpr rfl] at q1
    exact when hD false (n ('_' :: q)) (fun z => absurd z (by decide)) fun _ => when hD true q1 (fun _ => Den_tl_v hd.toDedupDefs _ _) fun z => absurd z (by decide)
  · cases q with
    | nil => exact when hD true (n []) (fun _ => eId hd.base _) fun z => absurd z (by decide)
    | cons x q =>
      have q1 := run2 hD (both hD (one (reg := reg) (ch x) (q.map ch)) (const hD (ch '_') _)) (Den_eq_v hd.toDedupDefs _ _)
      rw [show veq (ch x) (ch '_') = decide (x = '_') from Numerals.veq_ch x '_', decide_eq_false (clean x rfl)] at q1
      exact when hD false (n (x :: q)) (fun z => absurd z (by decide)) fun _ => when hD false q1 (fun z => absurd z (by decide)) fun _ => eId hd.base _

end
end Core.Letters
