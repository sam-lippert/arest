import LambdaHost.Core.TextTests
/-
A TEXT AS JSON SPELLS IT (RFC 8259, section 7), AND READ BACK.
-/
namespace Core.Quoted
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs)

structure QuoteDefs (defs : Defs) : Prop extends TextDefs defs where
  find : Theta.FindDefs defs
  quote : defs["quote_str"]? = some L.«quote_str»
  esc : defs["quote_str:esc"]? = some L.«quote_str:esc»
  ctl : defs["quote_str:ctl"]? = some L.«quote_str:ctl»
  ctls : defs["quote_str:ctls"]? = some L.«quote_str:ctls»

/-- A digit of sixteen, in small letters. -/
def hexd (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- A control character as JSON spells it: a backspace, a tab and a form feed by their letters, and any other by its number. -/
def control (c : Char) : List Char :=
  if c.toNat = 8 then ['\\', 'b'] else if c.toNat = 9 then ['\\', 't'] else if c.toNat = 12 then ['\\', 'f']
  else ['\\', 'u', '0', '0', hexd (c.toNat / 16), hexd (c.toNat % 16)]

/-- A character as JSON spells it. -/
def esc (c : Char) : List Char :=
  if c = '\\' then ['\\', '\\'] else if c = '"' then ['\\', '"'] else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if c.toNat < 32 then control c else [c]

/-- The control characters that quote_str looks up. -/
def CTLS : List Char := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12] ++ (List.range 18).map (· + 14)).map Char.ofNat)

section
variable {defs : Defs} {reg : Reg} (hd : QuoteDefs defs)
include hd

theorem Den_lt_c (f g x : V) (a b : Char) (hf : Den defs reg f x = some (ch a)) (hg : Den defs reg g x = some (ch b)) :
    Den defs reg (.q #[.s "COMP", .s "lt", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (a < b))) := by
  have := run2 hd.toDecDefs (both hd.toDecDefs hf hg) (Numerals.Den_lt_s hd.toNumDefs _ _)
  have e := Numerals.ge_single a b
  rw [show (compare (String.singleton a) (String.singleton b) == .lt) = decide (a < b) by
    rw [show decide (a < b) = !decide (b ≤ a) by rw [Bool.eq_iff_iff]; simp [Char.not_le], ← e]
    cases compare (String.singleton a) (String.singleton b) <;> rfl] at this
  exact this

theorem Den_ctls (x : V) : Den defs reg (.s "quote_str:ctls") x = some (.q ((CTLS.map fun c => ((ch c), [V.s (String.ofList (control c))])).map fun d => V.q (d.1 :: d.2).toArray).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.ctls]
  have k := fun l : List V => const hD (reg := reg) (.q l.toArray) x
  have cat := fun l m : List V => Den_cat_v hd.toDedupDefs (reg := reg) l m
  exact run2 hD (both hD (run2 hD (both hD (k _) (k _)) (cat _ _)) (run2 hD (both hD (k _) (k _)) (cat _ _))) (cat _ _)

omit hd in
theorem control_in (c : Char) (h : c.toNat < 32) (h1 : c ≠ '\n') (h2 : c ≠ '\r') : c ∈ CTLS := by
  have e : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
  rw [e] at h1 h2 ⊢
  generalize c.toNat = n at *
  clear e
  revert h1 h2
  revert n
  decide

theorem Den_control (c : Char) (h : c.toNat < 32) (h1 : c ≠ '\n') (h2 : c ≠ '\r') : Den defs reg (.s "quote_str:ctl") (ch c) = some (.s (String.ofList (control c))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.ctl]
  have f := Theta.Den_find_desc hd.find (reg := reg) (ch c) (CTLS.map fun c => ((ch c), [V.s (String.ofList (control c))]))
  have found : ((CTLS.map fun c => ((ch c), [V.s (String.ofList (control c))])).find? fun d => veq (ch c) d.1) = some (ch c, [V.s (String.ofList (control c))]) := by
    have m := control_in c h h1 h2
    generalize CTLS = l at m
    induction l with
    | nil => cases m
    | cons x l ih =>
      rw [List.map_cons, List.find?_cons]
      show (match veq (ch c) (ch x) with | true => _ | false => _) = _
      rw [Numerals.veq_ch]
      by_cases e : c = x
      · rw [e, decide_eq_true rfl]
      · rw [decide_eq_false e]; exact ih ((List.mem_cons.mp m).resolve_left e)
  rw [found] at f
  exact run2 hD (run2 hD (both hD (eId hd.base _) (Den_ctls hd _)) f) (two _ _ [])

theorem Den_esc (c : Char) : Den defs reg (.s "quote_str:esc") (ch c) = some (.s (String.ofList (esc c))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.esc]
  have i := eId (defs := defs) (reg := reg) hd.base (ch c)
  have k := fun d : Char => const hD (reg := reg) (ch d) (ch c)
  have is := fun d => Letters.Den_is hd.toCaseDefs (reg := reg) c d
  have nl : ∀ a b : Char, a < b → b < c → c ≠ a := fun a b h1 h2 e => by subst e; exact absurd (Char.lt_trans h1 h2) (Char.lt_irrefl _)
  have big : ∀ d : Char, d < c → 32 ≤ d.toNat → ¬ c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ d := fun d h g => by
    have h : d.toNat < c.toNat := h
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> rintro rfl
    · simp at h; omega
    · simp at h; omega
    · exact absurd h (Nat.lt_irrefl _)
  unfold esc
  refine when hD _ (Den_lt_c hd _ _ _ _ _ (k '\\') i) (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    obtain ⟨a, b, d, e⟩ := big _ h (by decide)
    obtain ⟨_, _, _, e'⟩ := big '"' (Char.lt_trans (by decide) h) (by decide)
    rw [ite_eq_right e, ite_eq_right e', ite_eq_right b, ite_eq_right d, ite_eq_right a]; exact i
  refine when hD _ (is '\\') (fun h => ?_) fun h1 => ?_
  · rw [ite_eq_left (of_decide_eq_true h)]; exact const hD _ _
  rw [ite_eq_right (of_decide_eq_false h1)]
  refine when hD _ (Den_lt_c hd _ _ _ _ _ (k '"') i) (fun h => ?_) fun h => ?_
  · have h := of_decide_eq_true h
    obtain ⟨a, b, d, e⟩ := big _ h (by decide)
    rw [ite_eq_right e, ite_eq_right b, ite_eq_right d, ite_eq_right a]; exact i
  refine when hD _ (is '"') (fun h => ?_) fun h2 => ?_
  · rw [ite_eq_left (of_decide_eq_true h)]; exact const hD _ _
  rw [ite_eq_right (of_decide_eq_false h2)]
  have e : ∀ n : Nat, decide (c < ' ') = decide (c.toNat < 32) := fun _ => rfl
  refine when hD _ (Den_lt_c hd _ _ _ _ _ i (k ' ')) (fun h => ?_) fun h => ?_
  · have h : c.toNat < 32 := of_decide_eq_true h
    refine when hD _ (is '\n') (fun g => ?_) fun g => ?_
    · rw [ite_eq_left (of_decide_eq_true g)]; exact const hD _ _
    rw [ite_eq_right (of_decide_eq_false g)]
    refine when hD _ (is '\r') (fun f => ?_) fun f => ?_
    · rw [ite_eq_left (of_decide_eq_true f)]; exact const hD _ _
    rw [ite_eq_right (of_decide_eq_false f), ite_eq_left h]
    exact Den_control hd c h (of_decide_eq_false g) (of_decide_eq_false f)
  · have h : ¬ c.toNat < 32 := of_decide_eq_false h
    rw [ite_eq_right (by rintro rfl; exact h (by decide)), ite_eq_right (by rintro rfl; exact h (by decide)), ite_eq_right h]; exact i

omit hd in
/-- A text in JSON. -/
def quoted (cs : List Char) : List Char := '"' :: (cs.flatMap esc ++ ['"'])

omit hd in
/-- And as a text. -/
def quote (t : String) : String := String.ofList (quoted t.toList)

/-- **quote_str: a text as JSON spells it.** -/
theorem Den_quote (t : String) : Den defs reg (.s "quote_str") (.s t) = some (.s (quote t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.quote]
  have body := Letters.Den_by_character hd.toCaseDefs (Den_esc hd (reg := reg)) t
  have w := Texts.Den_write hd.toTextDefs (reg := reg) [['"'], t.toList.flatMap esc, ['"']]
  rw [show [['"'], t.toList.flatMap esc, ['"']].flatten = quoted t.toList by simp [quoted]] at w
  exact run2 hD (both hD (const hD _ _) (three hD (const hD (ch '"') _) body (const hD (ch '"') _))) w

end
end Core.Quoted
