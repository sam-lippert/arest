import LambdaHost.Core.Quoted
import LambdaHost.Core.Hosts
import LambdaHost.Core.SortCost
/-
A JSON TEXT READ (RFC 8259): what the grammar spells is the value that is read, and what follows it is left.
-/
namespace Core.Json
DEFS_OF("../../../../lambda/base", "json:read", "json:val", "json:pick", "json:sp", "json:delim", "json:ws",
  "json:str", "json:str_end", "json:str_step", "json:numbered", "json:four", "json:ascii", "json:unesc", "json:word",
  "json:stray", "json:word_end", "json:obj", "json:obj_end", "json:member", "json:arr", "json:arr_end", "json:more",
  "json:next", "json:rest");
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on add_n sub_n mul_n gt_n lt_n le_n eq_n num Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Letters (CaseDefs)
open Core.Texts (TextDefs)
open Core.Addresses (AddressDefs dig Den_digits dig_le)

structure JsonDefs (defs : Defs) : Prop extends AddressDefs defs where
  read : defs["json:read"]? = some L.«json:read»
  val : defs["json:val"]? = some L.«json:val»
  pick : defs["json:pick"]? = some L.«json:pick»
  sp : defs["json:sp"]? = some L.«json:sp»
  delim : defs["json:delim"]? = some L.«json:delim»
  ws : defs["json:ws"]? = some L.«json:ws»
  str : defs["json:str"]? = some L.«json:str»
  str_end : defs["json:str_end"]? = some L.«json:str_end»
  str_step : defs["json:str_step"]? = some L.«json:str_step»
  numberedJ : defs["json:numbered"]? = some L.«json:numbered»
  four_ : defs["json:four"]? = some L.«json:four»
  asciiJ : defs["json:ascii"]? = some L.«json:ascii»
  unesc : defs["json:unesc"]? = some L.«json:unesc»
  word : defs["json:word"]? = some L.«json:word»
  stray : defs["json:stray"]? = some L.«json:stray»
  word_end : defs["json:word_end"]? = some L.«json:word_end»
  scalar : defs["json:scalar"]? = some Numerals.L.«json:scalar»
  obj : defs["json:obj"]? = some L.«json:obj»
  obj_end : defs["json:obj_end"]? = some L.«json:obj_end»
  member_ : defs["json:member"]? = some L.«json:member»
  arr : defs["json:arr"]? = some L.«json:arr»
  arr_end : defs["json:arr_end"]? = some L.«json:arr_end»
  more : defs["json:more"]? = some L.«json:more»
  next : defs["json:next"]? = some L.«json:next»
  rest : defs["json:rest"]? = some L.«json:rest»
  stream : defs["theta:stream"]? = some L.«theta:stream»

/-- Characters as a stream: the first beside the rest. -/
def st : List Char → V
  | [] => .q #[]
  | c :: cs => .q #[ch c, st cs]

/-- The blanks of JSON. -/
def Blank (c : Char) : Prop := c ∈ [' ', '\n', '\r', '\t']
instance : DecidablePred Blank := fun c => inferInstanceAs (Decidable (c ∈ [' ', '\n', '\r', '\t']))

section
variable {defs : Defs} {reg : Reg} (hd : JsonDefs defs)
include hd

theorem Den_stream (cs : List Char) : Den defs reg (.s "theta:stream") (chs cs) = some (st cs) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.stream]
  have ap := Den_append_phi hd.toBaseDefs (reg := reg) (cs.map ch)
  refine run2 hD ap ((Den_insert defs reg hd.insert _ _).trans ?_)
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.cons_append]
    refine (insL_on (by simp) (ih (Den_append_phi hd.toBaseDefs (reg := reg) (cs.map ch)))).trans ?_
    exact both hD (one _ _) (two _ _ [])

/-- A loop that passes characters of a stream, while they pass a test, and keeps what it has read in front of them. -/
theorem Den_ws (w cs : List Char) (hw : ∀ c ∈ w, Blank c) (h : ∀ c, cs.head? = some c → ¬ Blank c) : Den defs reg (.s "json:ws") (st (w ++ cs)) = some (st cs) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.ws]
  have isb : ∀ c (r : V), Den defs reg (.q #[.s "COMP", .s "json:sp", .n 1]) (.q #[ch c, r]) = some (Mu.tv (decide (Blank c))) := fun c r => by
    refine run2 hD (one _ _) ?_
    rw [Den_def defs reg hd.sp]
    exact run2 hD (both hD (eId hd.base _) (const hD _ _)) (Addresses.Den_char_in hd.toAddressDefs c [' ', '\n', '\r', '\t'])
  induction w with
  | nil =>
    cases cs with
    | nil => exact W_stop hd.while_ (when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun h => by cases h) rfl
    | cons c cs =>
      refine W_stop hd.while_ (when hD false (Den_null_v hd.toDedupDefs [ch c, st cs]) (fun h => by cases h) fun _ => isb c (st cs)) ?_
      rw [decide_eq_false (h c rfl)]; rfl
  | cons c w ih =>
    refine (W_step hd.while_ (when hD false (Den_null_v hd.toDedupDefs [ch c, st (w ++ cs)]) (fun h => by cases h) fun _ => isb c (st (w ++ cs))) ?_ (two _ _ [])).trans (ih fun c m => hw c (List.mem_cons_of_mem _ m))
    rw [decide_eq_true (hw c (by simp))]; rfl

/-- A loop's test, where a stream is not at its end. -/
theorem goes {p g x v : V} (hp : Den defs reg p x = some (Mu.tv false)) (hg : Den defs reg g x = some v) :
    Den defs reg (.q #[.s "COND", p, .q #[.s "CONST", .s "F"], g]) x = some v := when hd.toDecDefs false hp (fun h => by cases h) fun _ => hg

theorem st_null (cs : List Char) : Den defs reg (.s "null") (st cs) = some (Mu.tv cs.isEmpty) := by
  cases cs with
  | nil => exact Den_null_v hd.toDedupDefs []
  | cons c cs => exact Den_null_v hd.toDedupDefs [ch c, st cs]

/-! ## Strings -/

omit hd in
/-- How JSON may spell a character inside a string: as it is, after a backslash by its letter, or as the number of one of ASCII in sixteens. -/
inductive Piece : Char → List Char → Prop
  | plain {c : Char} : c ≠ '"' → c ≠ '\\' → Piece c [c]
  | short {c : Char} (e : Char) : (e, c) ∈ [('"', '"'), ('\\', '\\'), ('/', '/'), ('n', '\n'), ('t', '\t'), ('r', '\r'), ('b', '\x08'), ('f', '\x0c')] → Piece c ['\\', e]
  | coded {c : Char} (a b : Char) : c.toNat < 128 → dig a = c.toNat / 16 + 1 → dig b = c.toNat % 16 + 1 → Piece c ['\\', 'u', '0', '0', a, b]

omit hd in
/-- What may stand between the quotes of a string for some characters. -/
inductive Body : List Char → List Char → Prop
  | nil : Body [] []
  | cons {c : Char} {p cs s : List Char} : Piece c p → Body cs s → Body (c :: cs) (p ++ s)

theorem Den_four (a b c d : Char) (t : List Char) : Den defs reg (.s "json:four") (st (a :: b :: c :: d :: t)) = some (.q #[chs [a, b, c, d], st t]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.four_]
  have go : ∀ (acc : List Char) (x : Char) (t : List Char), acc.length < 4 →
      Den defs reg (lam% S(A("WHILE"), S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")), S(A("COMP"), A("lt"), S(A("CONS"), S(A("COMP"), A("length"), N(1)), K(N(4))))),
        S(A("CONS"), S(A("COMP"), A("apndr"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(2)))), S(A("COMP"), N(2), N(2))))) (.q #[chs acc, st (x :: t)]) =
      Den defs reg (lam% S(A("WHILE"), S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")), S(A("COMP"), A("lt"), S(A("CONS"), S(A("COMP"), A("length"), N(1)), K(N(4))))),
        S(A("CONS"), S(A("COMP"), A("apndr"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(2)))), S(A("COMP"), N(2), N(2))))) (.q #[chs (acc ++ [x]), st t]) := fun acc x t h => by
    have s1 := one (defs := defs) (reg := reg) (chs acc) [st (x :: t)]
    have s2 := two (defs := defs) (reg := reg) (chs acc) (st (x :: t)) []
    have len := run2 hD s1 (Den_length_v hd.toDedupDefs (acc.map ch))
    rw [List.length_map] at len
    have l := lt_n hd.toDecDefs len (num hd.toDecDefs _ 4)
    rw [decide_eq_true h] at l
    have b := both hD (run2 hD (both hD s1 (run2 hD s2 (one _ [_]))) (Den_apndr' hd.toDedupDefs (acc.map ch) (ch x))) (run2 hD s2 (two (ch x) (st t) []))
    refine (W_step hd.while_ (goes hd (run2 hD s2 (Den_null_v hd.toDedupDefs [ch x, st t])) l) rfl b).trans ?_
    rw [chs, List.map_append]; rfl
  refine run2 hD (both hD (const hD (chs []) _) (eId hd.base _)) ?_
  rw [go [] a _ (by simp), List.nil_append, go [a] b _ (by simp), go ([a] ++ [b]) c _ (by simp), go ([a] ++ [b] ++ [c]) d _ (by simp)]
  have s1 := one (defs := defs) (reg := reg) (chs [a, b, c, d]) [st t]
  have len := lt_n hd.toDecDefs (run2 hD s1 (Den_length_v hd.toDedupDefs [ch a, ch b, ch c, ch d])) (num hd.toDecDefs _ 4)
  have n := run2 hD (two (reg := reg) (chs [a, b, c, d]) (st t) []) (show Den defs reg (.s "null") (st t) = some (Mu.tv t.isEmpty) by
    cases t with
    | nil => exact Den_null_v hd.toDedupDefs []
    | cons x t => exact Den_null_v hd.toDedupDefs [ch x, st t])
  exact W_stop hd.while_ (b := Mu.F) (when hD _ n (fun _ => const hD _ _) fun _ => len) rfl

theorem Den_ascii_of (a b : Char) (n : Nat) (hn : n < 128) (ha : dig a = n / 16 + 1) (hb : dig b = n % 16 + 1) :
    Den defs reg (.s "json:ascii") (chs ['0', '0', a, b]) = some (.q #[ch (Char.ofNat n)]) := by
  have hD := hd.toDecDefs
  have hA := hd.toAddressDefs
  rw [Den_def defs reg hd.asciiJ]
  have dg := Den_digits hA (reg := reg) ['0', '0', a, b]
  rw [show (['0', '0', a, b].map fun c => V.n (dig c : Nat)) = [.n (1 : Nat), .n (1 : Nat), .n (n / 16 + 1 : Nat), .n (n % 16 + 1 : Nat)] by
    simp only [List.map_cons, List.map_nil, ha, hb]; rfl] at dg
  refine run2 hD dg ?_
  have s := fun (i : Nat) (h : i < 4) => nth (defs := defs) (reg := reg) [.n (1 : Nat), .n (1 : Nat), .n (n / 16 + 1 : Nat), .n (n % 16 + 1 : Nat)] i (by simpa using h)
  have t3 := s 2 (by decide)
  have t4 := s 3 (by decide)
  have len := Den_length_v hd.toDedupDefs (reg := reg) [.n (1 : Nat), .n (1 : Nat), .n (n / 16 + 1 : Nat), .n (n % 16 + 1 : Nat)]
  have t := Texts.andThen hd.toTextDefs (eq_n hD len (num hD _ 4)) fun _ => Texts.andThen hd.toTextDefs (eq_n hD (s 0 (by decide)) (num hD _ 1)) fun _ =>
    Texts.andThen hd.toTextDefs (eq_n hD (s 1 (by decide)) (num hD _ 1)) fun _ => Texts.andThen hd.toTextDefs (gt_n hD t3 (num hD _ 0)) fun _ =>
    Texts.andThen hd.toTextDefs (lt_n hD t3 (num hD _ 9)) fun _ => gt_n hD t4 (num hD _ 0)
  have sum := sub_n hD (add_n hD (mul_n hD (num hD _ 16) t3 (by omega)) t4 (by omega)) (num hD _ 17) (by omega) (by omega)
  rw [show 16 * (n / 16 + 1) + (n % 16 + 1) - 17 = n by omega] at sum
  refine when hD true (t.trans ?_) (fun _ => single hD (run3 hD (both hD (Texts.Den_ascii hd.toTextDefs _) sum) (Texts.Den_ascii_at hd.toTextDefs n hn) (one _ _))) fun h => by cases h
  refine congrArg (fun b => some (Mu.tv b)) ?_
  simp; omega

/-- One more member pushed on a builder, which a loop keeps first. -/
theorem Den_pushed {b x f v : V} {acc : List V} (hb : BuiltN b acc) (h1 : Den defs reg (.n 1) x = some b)
    (h : Den defs reg f x = some v) :
    ∃ b', Den defs reg (.q #[.s "COMP", .s "theta:push", .q #[.s "CONS", .n 1, f]]) x = some b' ∧ BuiltN b' (acc ++ [v]) := by
  obtain ⟨b', hw, hb'⟩ := k_push hd.toDedupDefs (reg := reg) hb v
  exact ⟨b', run2 hd.toDecDefs (both hd.toDecDefs h1 h) hw.den, hb'⟩

/-- One more of a string's characters read, however it is spelled. -/
theorem Den_step (c : Char) (p : List Char) (h : Piece c p) {b : V} {acc : List Char} (hb : BuiltN b (acc.map ch))
    (t : List Char) (ht : t ≠ []) :
    ∃ b', Den defs reg (.s "json:str_step") (.q #[b, st (p ++ t)]) = some (.q #[b', st t]) ∧
      BuiltN b' ((acc ++ [c]).map ch) := by
  have hD := hd.toDecDefs
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [Den_def defs reg hd.str_step]
  have test : ∀ (x : Char) (r : List Char), r ≠ [] → Den defs reg (lam% S(A("COND"), S(A("COMP"), A("null"), N(2), N(2)), K(A("F")), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), N(1), N(2)), K(A("\\"))))))
      (.q #[b, st (x :: r)]) = some (Mu.tv (decide (x = '\\'))) := fun x r hr => by
    have s2 := two (defs := defs) (reg := reg) b (st (x :: r)) []
    have n := run3 hD s2 (two (ch x) (st r) []) (st_null hd r)
    rw [show r.isEmpty = false by cases r with | nil => exact absurd rfl hr | cons => rfl] at n
    have q := run2 hD (both hD (run2 hD s2 (one (ch x) [st r])) (const hD (ch '\\') _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [Numerals.veq_ch] at q
    exact goes hd n q
  cases h with
  | plain h1 h2 =>
    have s1 := one (defs := defs) (reg := reg) b [st (c :: t)]
    have s2 := two (defs := defs) (reg := reg) b (st (c :: t)) []
    obtain ⟨b', e, hb'⟩ := Den_pushed hd hb s1 (run2 hD s2 (one (ch c) [st t]))
    refine ⟨b', when hD _ (test c t ht) (fun h => absurd (of_decide_eq_true h) h2) fun _ => ?_, hb'⟩
    exact both hD e (run2 hD s2 (two _ _ []))
  | short e h =>
    have s1 := one (defs := defs) (reg := reg) b [st ('\\' :: e :: t)]
    have s2 := two (defs := defs) (reg := reg) b (st ('\\' :: e :: t)) []
    have s3 := run2 hD s2 (two (ch '\\') (st (e :: t)) [])
    have se := run3 hD s2 (two (ch '\\') (st (e :: t)) []) (one (ch e) [st t])
    have u := run2 hD (both hD se (const hD (ch 'u') _)) (Den_eq_v hd.toDedupDefs _ _)
    rw [Numerals.veq_ch] at u
    have un : Den defs reg (.s "json:unesc") (ch e) = some (ch c) := by
      rw [Den_def defs reg hd.unesc]
      have is := fun d => Letters.Den_is hd.toCaseDefs (reg := reg) e d
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      iterate 3 exact when hD false (is 'n') (fun h => by cases h) fun _ => when hD false (is 't') (fun h => by cases h) fun _ => when hD false (is 'r') (fun h => by cases h) fun _ =>
                    when hD false (is 'b') (fun h => by cases h) fun _ => when hD false (is 'f') (fun h => by cases h) fun _ => eId hd.base _
      · exact when hD true (is 'n') (fun _ => const hD _ _) fun h => by cases h
      · exact when hD false (is 'n') (fun h => by cases h) fun _ => when hD true (is 't') (fun _ => const hD _ _) fun h => by cases h
      · exact when hD false (is 'n') (fun h => by cases h) fun _ => when hD false (is 't') (fun h => by cases h) fun _ => when hD true (is 'r') (fun _ => const hD _ _) fun h => by cases h
      · exact when hD false (is 'n') (fun h => by cases h) fun _ => when hD false (is 't') (fun h => by cases h) fun _ => when hD false (is 'r') (fun h => by cases h) fun _ =>
          when hD true (is 'b') (fun _ => const hD _ _) fun h => by cases h
      · exact when hD false (is 'n') (fun h => by cases h) fun _ => when hD false (is 't') (fun h => by cases h) fun _ => when hD false (is 'r') (fun h => by cases h) fun _ =>
          when hD false (is 'b') (fun h => by cases h) fun _ => when hD true (is 'f') (fun _ => const hD _ _) fun h => by cases h
    obtain ⟨b', e', hb'⟩ := Den_pushed hd hb s1 (run4 hD s2 (two (ch '\\') (st (e :: t)) []) (one (ch e) [st t]) un)
    refine ⟨b', when hD true (test '\\' (e :: t) (by simp)) (fun _ => ?_) fun h => (by cases h), hb'⟩
    refine when hD _ u (fun h' => ?_) fun _ => ?_
    · have := of_decide_eq_true h'
      subst this
      simp at h
    · exact both hD e' (run3 hD s2 (two (ch '\\') (st (e :: t)) []) (two (ch e) (st t) []))
  | coded a d h ha hb0 =>
    have s1 := one (defs := defs) (reg := reg) b [st ('\\' :: 'u' :: '0' :: '0' :: a :: d :: t)]
    have s2 := two (defs := defs) (reg := reg) b (st ('\\' :: 'u' :: '0' :: '0' :: a :: d :: t)) []
    have back := two (defs := defs) (reg := reg) (ch '\\') (st ('u' :: '0' :: '0' :: a :: d :: t)) []
    have se := run3 hD s2 back (one (ch 'u') [st ('0' :: '0' :: a :: d :: t)])
    have u := run2 hD (both hD se (const hD (ch 'u') _)) (Den_eq_v hd.toDedupDefs _ _)
    have fo := Den_four hd (reg := reg) '0' '0' a d t
    obtain ⟨b', hw, hb'⟩ := k_push hd.toDedupDefs (reg := reg) hb (ch c)
    refine ⟨b', when hD true (test '\\' ('u' :: '0' :: '0' :: a :: d :: t) (by simp)) (fun _ => ?_) fun h => (by cases h), hb'⟩
    refine when hD true u (fun _ => ?_) fun h => by cases h
    rw [Den_def defs reg hd.numberedJ]
    have s4 := run3 hD s2 back (two (ch 'u') (st ('0' :: '0' :: a :: d :: t)) [])
    have fo := run4 hD s2 back (two (ch 'u') (st ('0' :: '0' :: a :: d :: t)) []) fo
    refine run3 hD (three hD s1 s4 fo) (four hD (run3 hD (third _ _ _ []) (one _ [_]) (Den_ascii_of hd a d c.toNat h ha hb0)) (one _ _) (two _ _ _) (run2 hD (third _ _ _ []) (two _ _ []))) ?_
    rw [Char.ofNat_toNat]
    refine when hD false (run2 hD (one _ _) (Den_null_v hd.toDedupDefs [ch c])) (fun h => by cases h) fun _ => ?_
    exact both hD (run2 hD (both hD (two (reg := reg) (.q #[ch c]) b [st ('0' :: '0' :: a :: d :: t), st t]) (run2 hD (one _ _) (one (ch c) []))) hw.den)
      (nth [.q #[ch c], b, st ('0' :: '0' :: a :: d :: t), st t] 3 (by simp))

omit hd in
/-- What ends a bare word. -/
def Delim (c : Char) : Prop := c ∈ [' ', '\n', '\r', '\t', ',', '}', ']', ':']
instance : DecidablePred Delim := fun c => inferInstanceAs (Decidable (c ∈ [' ', '\n', '\r', '\t', ',', '}', ']', ':']))

omit hd in
theorem Blank.delim {c : Char} (h : Blank c) : Delim c := by
  simp only [Blank, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Delim, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h <;> simp [h]

theorem Den_rest (c : Char) (cs : List Char) : Den defs reg (.s "json:rest") (st (c :: cs)) = some (st cs) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.rest]
  exact when hD false (st_null hd (c :: cs)) (fun h => by cases h) fun _ => two _ _ []

/-- Whether a loop's stream stands at a given character. -/
theorem Den_at (a : V) (c e : Char) (cs : List Char) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 2], .q #[.s "CONST", ch e]]]) (.q #[a, st (c :: cs)]) = some (Mu.tv (decide (c = e))) := by
  have hD := hd.toDecDefs
  have q := run2 hD (both hD (run2 hD (two (reg := reg) a (st (c :: cs)) []) (one (ch c) [st cs])) (const hD (ch e) _)) (Den_eq_v hd.toDedupDefs _ _)
  rwa [Numerals.veq_ch] at q

theorem Den_not_at (a : V) (c e : Char) (cs : List Char) :
    Den defs reg (.q #[.s "COND", .q #[.s "COMP", .s "null", .n 2], .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "not", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 2], .q #[.s "CONST", ch e]]]]])
      (.q #[a, st (c :: cs)]) = some (Mu.tv (!decide (c = e))) :=
  goes hd (run2 hd.toDecDefs (two _ _ []) (st_null hd (c :: cs))) (run2 hd.toDecDefs (Den_at hd a c e cs) (Den_not_v hd.toDedupDefs _))

/-- json:str: a string's text, past its opening quote. -/
theorem Den_str (cs s rest : List Char) (h : Body cs s) : Den defs reg (.s "json:str") (st (s ++ '"' :: rest)) = some (.q #[.s (String.ofList cs), st rest]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.str]
  have go : ∀ acc b, BuiltN b (acc.map ch) → ∃ b', Den defs reg (lam% S(A("WHILE"), S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")), S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), N(1), N(2)), K(A("\"")))))),
      A("json:str_step"))) (.q #[b, st (s ++ '"' :: rest)]) = some (.q #[b', st ('"' :: rest)]) ∧ BuiltN b' ((acc ++ cs).map ch) := by
    induction h with
    | nil =>
      intro acc b hb
      rw [List.append_nil]
      exact ⟨b, W_stop hd.while_ (b := Mu.F) (Den_not_at hd _ '"' '"' rest) rfl, hb⟩
    | @cons c p cs s hp _ ih =>
      intro acc b hb
      obtain ⟨b1, st1, hb1⟩ := Den_step hd (reg := reg) c p hp hb (s ++ '"' :: rest) (by simp)
      obtain ⟨b2, st2, hb2⟩ := ih (acc ++ [c]) b1 hb1
      rw [List.append_assoc]
      have t : ∃ d r, p ++ (s ++ '"' :: rest) = d :: r ∧ d ≠ '"' := by
        cases hp with
        | plain h1 h2 => exact ⟨c, _, rfl, h1⟩
        | short e h => exact ⟨'\\', _, rfl, by decide⟩
        | coded a b => exact ⟨'\\', _, rfl, by decide⟩
      obtain ⟨d, r, e, hne⟩ := t
      rw [e] at st1 ⊢
      refine ⟨b2, (W_step hd.while_ (b := Mu.T) ((Den_not_at hd _ d '"' r).trans (by rw [decide_eq_false hne]; rfl)) rfl st1).trans st2, ?_⟩
      rw [List.append_assoc] at hb2
      exact hb2
  obtain ⟨b, hgo, hb⟩ := go [] _ builtN_empty
  refine run3 hD (both hD (const hD _ _) (eId hd.base _)) hgo ?_
  rw [Den_def defs reg hd.str_end]
  rw [List.nil_append] at hb
  exact both hD (run2 hD (both hD (const hD (.s "") _) (run2 hD (one _ _) (k_pushed hd.toDedupDefs hb).den)) (Letters.Den_joined hd.toCaseDefs cs)) (run2 hD (two _ _ []) (Den_rest hd '"' rest))

/-! ## Words -/

omit hd in
/-- The value of a bare word: a number where it is a whole number that 64 bits hold, and its text otherwise. -/
def scalar (w : List Char) : V := if Numerals.whole (String.ofList w) then .n (Numerals.number (String.ofList w)) else .s (String.ofList w)

theorem Den_word (w rest : List Char) (hw : w ≠ []) (hd' : ∀ c ∈ w, ¬ Delim c) (hr : ∀ c, rest.head? = some c → Delim c) :
    Den defs reg (.s "json:word") (st (w ++ rest)) = some (.q #[scalar w, st rest]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.word]
  have test : ∀ (a : V) (c : Char) (cs : List Char), Den defs reg (lam% S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")), S(A("COMP"), A("not"), S(A("COMP"), A("json:delim"), N(1), N(2)))))
      (.q #[a, st (c :: cs)]) = some (Mu.tv (!decide (Delim c))) := fun a c cs => by
    refine goes hd (run2 hD (two _ _ []) (st_null hd (c :: cs))) (run2 hD (run3 hD (two _ _ []) (one (ch c) [st cs]) ?_) (Den_not_v hd.toDedupDefs _))
    rw [Den_def defs reg hd.delim]
    exact run2 hD (both hD (eId hd.base _) (const hD _ _)) (Addresses.Den_char_in hd.toAddressDefs c [' ', '\n', '\r', '\t', ',', '}', ']', ':'])
  have go : ∀ acc, Den defs reg (lam% S(A("WHILE"), S(A("COND"), S(A("COMP"), A("null"), N(2)), K(A("F")), S(A("COMP"), A("not"), S(A("COMP"), A("json:delim"), N(1), N(2)))),
      S(A("CONS"), S(A("COMP"), A("apndr"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(2)))), S(A("COMP"), N(2), N(2))))) (.q #[chs acc, st (w ++ rest)]) = some (.q #[chs (acc ++ w), st rest]) := by
    clear hw
    induction w with
    | nil =>
      intro acc
      rw [List.append_nil, List.nil_append]
      cases rest with
      | nil => exact W_stop hd.while_ (b := Mu.F) (when hD true (run2 hD (two _ _ []) (st_null hd [])) (fun _ => const hD _ _) fun h => by cases h) rfl
      | cons c cs => exact W_stop hd.while_ (b := Mu.F) ((test _ c cs).trans (by rw [decide_eq_true (hr c rfl)]; rfl)) rfl
    | cons c w ih =>
      intro acc
      have s2 := two (defs := defs) (reg := reg) (chs acc) (st (c :: (w ++ rest))) []
      have b := both hD (run2 hD (both hD (one (reg := reg) (chs acc) [st (c :: (w ++ rest))]) (run2 hD s2 (one (ch c) [st (w ++ rest)]))) (Den_apndr' hd.toDedupDefs (acc.map ch) (ch c))) (run2 hD s2 (two (ch c) (st (w ++ rest)) []))
      refine (W_step hd.while_ (b := Mu.T) ((test _ c (w ++ rest)).trans (by rw [decide_eq_false (hd' c (by simp))]; rfl)) rfl b).trans ?_
      rw [show V.q (acc.map ch ++ [ch c]).toArray = chs (acc ++ [c]) by rw [chs, List.map_append]; rfl]
      refine (ih (fun c m => hd' c (List.mem_cons_of_mem _ m)) (acc ++ [c])).trans ?_
      rw [List.append_assoc]; rfl
  have ne : Den defs reg (.s "json:stray") (.q #[chs w, st rest]) = some (.q #[chs w, st rest]) := by
    rw [Den_def defs reg hd.stray]
    have n := run2 hD (one (reg := reg) (chs w) [st rest]) (Den_null_v hd.toDedupDefs (w.map ch))
    rw [show (w.map ch).isEmpty = false by cases w with | nil => exact absurd rfl hw | cons => rfl] at n
    have a := run2 hD (both hD n (run3 hD (two (reg := reg) (chs w) (st rest) []) (st_null hd rest) (Den_not_v hd.toDedupDefs _))) (Den_and_v hd.toDedupDefs _ _)
    exact when hD false a (fun h => by cases h) fun _ => eId hd.base _
  refine run4 hD (both hD (const hD (chs []) _) (eId hd.base _)) (go []) ne ?_
  rw [Den_def defs reg hd.word_end]
  exact both hD (run3 hD (both hD (const hD (.s "") _) (one _ _)) (Letters.Den_joined hd.toCaseDefs w) (Numerals.Den_scalar hd.toNumDefs hd.scalar _)) (two _ _ [])

/-! ## Values -/

omit hd in
/-- What a part of a JSON text spells: a value or a member of an object, one of them or several between commas. -/
inductive Kind | value | member

omit hd in
inductive Part
  | one (k : Kind) (v : V)
  | all (k : Kind) (vs : List V)

omit hd in
/-- Blanks. -/
def Blanks (b : List Char) : Prop := ∀ c ∈ b, Blank c

omit hd in
/-- The grammar of JSON (RFC 8259), with the value that each text spells. A bare word is any run of characters that do not end one: `true`, `false`, `null`, a number. An array's value is its
sequence, and an object's is `<{}, <<name, value>, ...>>`. -/
inductive Spells : Part → List Char → Prop
  | string {cs s} : Body cs s → Spells (.one .value (.s (String.ofList cs))) ('"' :: (s ++ ['"']))
  | word {c w} : c ∉ ['"', '[', '{'] → (∀ d ∈ c :: w, ¬ Delim d) → Spells (.one .value (scalar (c :: w))) (c :: w)
  | array {b vs s} : Blanks b → Spells (.all .value vs) s → Spells (.one .value (.q vs.toArray)) ('[' :: (b ++ (s ++ [']'])))
  | object {b ms s} : Blanks b → Spells (.all .member ms) s → Spells (.one .value (.q #[.s "{}", .q ms.toArray])) ('{' :: (b ++ (s ++ ['}'])))
  | member {cs n b b' v s} : Body cs n → Blanks b → Blanks b' → Spells (.one .value v) s →
      Spells (.one .member (.q #[.s (String.ofList cs), v])) ('"' :: (n ++ '"' :: (b ++ ':' :: (b' ++ s))))
  | none {k} : Spells (.all k []) []
  | last {k v s b} : Spells (.one k v) s → Blanks b → Spells (.all k [v]) (s ++ b)
  | more {k v s b b' w vs r} : Spells (.one k v) s → Blanks b → Blanks b' → Spells (.all k (w :: vs)) r → Spells (.all k (v :: w :: vs)) (s ++ (b ++ ',' :: (b' ++ r)))

omit hd in
/-- What is spelled begins with a character that ends no word, and so with no blank. -/
def Starts : Part → List Char → Prop
  | .one _ _, s => ∃ c t, s = c :: t ∧ ¬ Delim c
  | .all _ vs, s => (vs = [] ∧ s = []) ∨ ∃ c t, s = c :: t ∧ ¬ Delim c

omit hd in
theorem Spells.starts {p s} (h : Spells p s) : Starts p s := by
  induction h with
  | string _ => exact ⟨_, _, rfl, by decide⟩
  | word _ h => exact ⟨_, _, rfl, h _ (by simp)⟩
  | array => exact ⟨_, _, rfl, by decide⟩
  | object => exact ⟨_, _, rfl, by decide⟩
  | member => exact ⟨_, _, rfl, by decide⟩
  | none => exact .inl ⟨rfl, rfl⟩
  | last _ _ ih => obtain ⟨c, t, rfl, h⟩ := ih; exact .inr ⟨c, _, rfl, h⟩
  | more _ _ _ _ ih _ => obtain ⟨c, t, rfl, h⟩ := ih; exact .inr ⟨c, _, rfl, h⟩

theorem Den_val (b cs : List Char) (hb : Blanks b) (h : ∀ c, cs.head? = some c → ¬ Blank c) : Den defs reg (.s "json:val") (st (b ++ cs)) = Den defs reg (.s "json:pick") (st cs) := by
  rw [Den_def defs reg hd.val]
  simp only [L.«json:val», eC hd.base, compL]
  show (Den defs reg (.s "json:ws") (st (b ++ cs))).bind (Den defs reg (.s "json:pick")) = _
  rw [Den_ws hd b cs hb h]; rfl

omit hd in
/-- The name of what reads a part, and the character that closes several of them. -/
def item : Kind → String
  | .value => "json:val"
  | .member => "json:member"

omit hd in
def close : Kind → Char
  | .value => ']'
  | .member => '}'

omit hd in
/-- The loop that reads the members of an array or an object. -/
def many (k : Kind) : V :=
  .q #[.s "WHILE", .q #[.s "COND", .q #[.s "COMP", .s "null", .n 2], .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "not", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 2], .q #[.s "CONST", ch (close k)]]]]],
    .q #[.s "COMP", .s "json:more", .q #[.s "CONS", .n 1, .q #[.s "COMP", .s (item k), .n 2]]]]

omit hd in
/-- What the reader makes of a part, whatever stands after it: after one, the end or what ends a word. -/
def Reads (defs : Defs) (reg : Reg) : Part → List Char → Prop
  | .one k v, s => ∀ rest, (∀ c, rest.head? = some c → Delim c) → Den defs reg (.s (item k)) (st (s ++ rest)) = some (.q #[v, st rest])
  | .all k vs, s => ∀ b acc rest, BuiltN b acc →
      ∃ b', Den defs reg (many k) (.q #[b, st (s ++ close k :: rest)]) = some (.q #[b', st (close k :: rest)]) ∧ BuiltN b' (acc ++ vs)

omit hd in
theorem close_delim (k : Kind) : Delim (close k) := by cases k <;> decide

omit hd in
theorem not_blank_of {c : Char} (h : ¬ Delim c) : ¬ Blank c := fun b => h b.delim

theorem Den_next (b : List Char) (c : Char) (cs : List Char) (hb : Blanks b) (hc : ¬ Blank c) (hn : c ≠ ',') : Den defs reg (.s "json:next") (st (b ++ c :: cs)) = some (st (c :: cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.next]
  refine run2 hD (Den_ws hd b (c :: cs) hb fun d h => by cases h; exact hc) ?_
  have q := run2 hD (both hD (one (reg := reg) (ch c) [st cs]) (const hD (ch ',') _)) (Den_eq_v hd.toDedupDefs _ _)
  rw [Numerals.veq_ch, decide_eq_false hn] at q
  exact when hD false (st_null hd (c :: cs)) (fun h => by cases h) fun _ => when hD false q (fun h => by cases h) fun _ => eId hd.base _

theorem Den_next_comma (b b' cs : List Char) (hb : Blanks b) (hb' : Blanks b') (h : ∀ c, cs.head? = some c → ¬ Blank c) :
    Den defs reg (.s "json:next") (st (b ++ ',' :: (b' ++ cs))) = some (st cs) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.next]
  refine run2 hD (Den_ws hd b (',' :: (b' ++ cs)) hb fun d h => by cases h; decide) ?_
  have q := run2 hD (both hD (one (reg := reg) (ch ',') [st (b' ++ cs)]) (const hD (ch ',') _)) (Den_eq_v hd.toDedupDefs _ _)
  rw [Numerals.veq_ch] at q
  exact when hD false (st_null hd (',' :: (b' ++ cs))) (fun h => by cases h) fun _ => when hD true q (fun _ => run2 hD (two _ _ []) (Den_ws hd b' cs hb' h)) fun h => by cases h

theorem many_step {k : Kind} {v : V} {s after r : List Char} (hs : ∃ c t, s = c :: t ∧ ¬ Delim c) {b : V} {acc : List V}
    (hb : BuiltN b acc) (read : Den defs reg (.s (item k)) (st (s ++ after)) = some (.q #[v, st after]))
    (next : Den defs reg (.s "json:next") (st after) = some (st r)) :
    ∃ b', Den defs reg (many k) (.q #[b, st (s ++ after)]) = Den defs reg (many k) (.q #[b', st r]) ∧ BuiltN b' (acc ++ [v]) := by
  have hD := hd.toDecDefs
  obtain ⟨c, t, rfl, hc⟩ := hs
  have s2 := two (defs := defs) (reg := reg) b (.q #[v, st after]) []
  obtain ⟨b', e, hb'⟩ := Den_pushed hd hb (one (reg := reg) b [.q #[v, st after]]) (run2 hD s2 (one v [st after]))
  refine ⟨b', W_step hd.while_ (b := Mu.T) ((Den_not_at hd _ c (close k) (t ++ after)).trans (by rw [decide_eq_false fun h : c = close k => hc (h ▸ close_delim k)]; rfl)) rfl ?_, hb'⟩
  refine run2 hD (both hD (one _ _) (run2 hD (two _ _ []) read)) ?_
  rw [Den_def defs reg hd.more]
  exact both hD e (run3 hD s2 (two v (st after) []) next)

theorem many_stop (k : Kind) (acc : V) (rest : List Char) : Den defs reg (many k) (.q #[acc, st (close k :: rest)]) = some (.q #[acc, st (close k :: rest)]) :=
  W_stop hd.while_ (b := Mu.F) ((Den_not_at hd _ (close k) (close k) rest).trans (by rw [decide_eq_true rfl]; rfl)) rfl

/-- json:pick by the first character. -/
theorem Den_pick (c : Char) (cs : List Char) (x : V)
    (h : if c = '{' then Den defs reg (.s "json:obj") (st cs) = some x else if c = '[' then Den defs reg (.s "json:arr") (st cs) = some x
      else if c = '"' then Den defs reg (.s "json:str") (st cs) = some x else Den defs reg (.s "json:word") (st (c :: cs)) = some x) :
    Den defs reg (.s "json:pick") (st (c :: cs)) = some x := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.pick]
  have q : ∀ e, Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", ch e]]]) (st (c :: cs)) = some (Mu.tv (decide (c = e))) := fun e => by
    have q := run2 hD (both hD (one (reg := reg) (ch c) [st cs]) (const hD (ch e) _)) (Den_eq_v hd.toDedupDefs _ _)
    rwa [Numerals.veq_ch] at q
  have s2 := two (defs := defs) (reg := reg) (ch c) (st cs) []
  refine when hD false (st_null hd (c :: cs)) (fun h => by cases h) fun _ => when hD _ (q '{') (fun e => ?_) fun e => when hD _ (q '[') (fun e' => ?_) fun e' => when hD _ (q '"') (fun e'' => ?_) fun e'' => ?_
  · rw [ite_eq_left (of_decide_eq_true e)] at h; exact run2 hD s2 h
  · rw [ite_eq_right (of_decide_eq_false e), ite_eq_left (of_decide_eq_true e')] at h; exact run2 hD s2 h
  · rw [ite_eq_right (of_decide_eq_false e), ite_eq_right (of_decide_eq_false e'), ite_eq_left (of_decide_eq_true e'')] at h; exact run2 hD s2 h
  · rwa [ite_eq_right (of_decide_eq_false e), ite_eq_right (of_decide_eq_false e'), ite_eq_right (of_decide_eq_false e'')] at h

omit hd in
/-- Several parts and what closes them begin with no blank. -/
theorem all_starts {k vs s} (h : Starts (.all k vs) s) (rest : List Char) : ∀ c, (s ++ close k :: rest).head? = some c → ¬ Blank c := by
  intro c e
  rcases h with ⟨_, rfl⟩ | ⟨d, t, rfl, hn⟩
  · cases e; cases k <;> decide
  · cases e; exact not_blank_of hn

/-- EVERY JSON TEXT IS READ AS THE VALUE THAT IT SPELLS, and what stands after it is left. -/
theorem reads {p s} (h : Spells p s) : Reads defs reg p s := by
  have hD := hd.toDecDefs
  have val : ∀ {c : Char} {t : List Char} {v : V}, ¬ Delim c → Den defs reg (.s "json:pick") (st (c :: t)) = some v → Den defs reg (.s "json:val") (st (c :: t)) = some v := fun {c t v} hc e =>
    (Den_val hd [] (c :: t) (fun _ m => by cases m) fun d h => by cases h; exact not_blank_of hc).trans e
  induction h with
  | @string cs s hb =>
    intro rest _
    rw [List.cons_append, List.append_assoc]
    exact val (by decide) (Den_pick hd '"' _ _ (Den_str hd cs s rest hb))
  | @word c w hc hw =>
    intro rest hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    refine val (hw c (by simp)) (Den_pick hd c _ _ ?_)
    rw [ite_eq_right hc.2.2, ite_eq_right hc.2.1, ite_eq_right hc.1]
    exact Den_word hd (c :: w) rest (by simp) hw hr
  | @array b vs s hb hs ih =>
    intro rest _
    refine val (by decide) (Den_pick hd '[' _ _ ?_)
    show Den defs reg (.s "json:arr") (st ((b ++ (s ++ [']'])) ++ rest)) = _
    rw [List.append_assoc, List.append_assoc, Den_def defs reg hd.arr]
    obtain ⟨b', e, hb'⟩ := ih _ [] rest builtN_empty
    refine run3 hD (both hD (const hD _ _) (Den_ws hd b _ hb (all_starts (k := .value) hs.starts rest))) e ?_
    rw [Den_def defs reg hd.arr_end]
    exact both hD (run2 hD (one _ _) (k_pushed hd.toDedupDefs hb').den) (run2 hD (two _ _ []) (Den_rest hd ']' rest))
  | @object b vs s hb hs ih =>
    intro rest _
    refine val (by decide) (Den_pick hd '{' _ _ ?_)
    show Den defs reg (.s "json:obj") (st ((b ++ (s ++ ['}'])) ++ rest)) = _
    rw [List.append_assoc, List.append_assoc, Den_def defs reg hd.obj]
    obtain ⟨b', e, hb'⟩ := ih _ [] rest builtN_empty
    refine run3 hD (both hD (const hD _ _) (Den_ws hd b _ hb (all_starts (k := .member) hs.starts rest))) e ?_
    rw [Den_def defs reg hd.obj_end]
    exact both hD (both hD (const hD (.s "{}") _) (run2 hD (one _ _) (k_pushed hd.toDedupDefs hb').den)) (run2 hD (two _ _ []) (Den_rest hd '}' rest))
  | @member cs n b b' v s hn hb hb' hs ih =>
    intro rest hr
    show Den defs reg (.s "json:member") (st (('"' :: (n ++ '"' :: (b ++ ':' :: (b' ++ s)))) ++ rest)) = _
    simp only [List.cons_append, List.append_assoc]
    rw [Den_def defs reg hd.member_]
    obtain ⟨c, t, rfl, hc⟩ := hs.starts
    have v1 := (Den_val hd (reg := reg) b' (c :: t ++ rest) hb' fun d h => by cases h; exact not_blank_of hc).trans
      ((Den_val hd (reg := reg) [] (c :: t ++ rest) (fun _ m => by cases m) fun d h => by cases h; exact not_blank_of hc).symm.trans (ih rest hr))
    have s2 := two (defs := defs) (reg := reg) (.s (String.ofList cs)) (st (b ++ ':' :: (b' ++ (c :: t ++ rest)))) []
    have w := Den_ws hd (reg := reg) b (':' :: (b' ++ (c :: t ++ rest))) hb fun d h => by cases h; decide
    have r := Den_rest hd (reg := reg) ':' (b' ++ (c :: t ++ rest))
    refine run3 hD (run2 hD (Den_rest hd '"' _) (Den_str hd cs n _ hn)) (both hD (one _ _) (run4 hD s2 w r v1)) ?_
    have t2 := two (defs := defs) (reg := reg) (.s (String.ofList cs)) (.q #[v, st rest]) []
    exact both hD (both hD (one _ _) (run2 hD t2 (one _ _))) (run2 hD t2 (two _ _ []))
  | @none k =>
    intro b acc rest hb
    rw [List.append_nil]
    exact ⟨b, many_stop hd k _ rest, hb⟩
  | @last k v s b hs hb ih =>
    intro a acc rest ha
    rw [List.append_assoc]
    have hk : ¬ Blank (close k) ∧ close k ≠ ',' := by cases k <;> decide
    have after : ∀ c, (b ++ close k :: rest).head? = some c → Delim c := by
      intro c e
      cases b with
      | nil => cases e; exact close_delim k
      | cons d b => cases e; exact (hb _ (by simp)).delim
    obtain ⟨a', e, ha'⟩ := many_step hd hs.starts ha (ih _ after) (Den_next hd b (close k) rest hb hk.1 hk.2)
    exact ⟨a', e.trans (many_stop hd k _ rest), ha'⟩
  | @more k v s b b' w vs r hs hb hb' hr ih ih' =>
    intro a acc rest ha
    rw [show (s ++ (b ++ ',' :: (b' ++ r))) ++ close k :: rest = s ++ (b ++ ',' :: (b' ++ (r ++ close k :: rest))) by simp]
    have after : ∀ c, (b ++ ',' :: (b' ++ (r ++ close k :: rest))).head? = some c → Delim c := by
      intro c e
      cases b with
      | nil => cases e; decide
      | cons d b => cases e; exact (hb _ (by simp)).delim
    obtain ⟨a', e, ha'⟩ := many_step hd hs.starts ha (ih _ after)
      (Den_next_comma hd b b' (r ++ close k :: rest) hb hb' (all_starts hr.starts rest))
    obtain ⟨a'', e', ha''⟩ := ih' a' _ rest ha'
    rw [List.append_assoc] at ha''
    exact ⟨a'', e.trans e', ha''⟩

/-- json:read: a JSON text, blanks around it or not, to the value that it spells. -/
theorem Den_read {v : V} {b s b' : List Char} (hb : Blanks b) (hb' : Blanks b') (h : Spells (.one .value v) s) :
    Den defs reg (.s "json:read") (.s (String.ofList (b ++ (s ++ b')))) = some v := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.read]
  obtain ⟨c, t, rfl, hc⟩ := h.starts
  have starts : ∀ d, (c :: t ++ b').head? = some d → ¬ Blank d := fun d e => by cases e; exact not_blank_of hc
  have e : Den defs reg (.s "json:val") (st (b ++ (c :: t ++ b'))) = some (.q #[v, st b']) :=
    (Den_val hd b _ hb starts).trans ((Den_val hd [] _ (fun _ m => by cases m) starts).symm.trans (reads hd h b' fun d m => by
      cases b' with
      | nil => cases m
      | cons x b' => cases m; exact (hb' _ (by simp)).delim))
  refine run4 hD ?_ (Den_stream hd (b ++ (c :: t ++ b'))) e (one _ _)
  have := Den_chs hd.toNumDefs (reg := reg) (String.ofList (b ++ (c :: t ++ b')))
  rwa [String.toList_ofList] at this

/-! ## What quote_str writes is read back -/

omit hd in
theorem dig_hexd : ∀ n : Nat, n < 16 → dig (Quoted.hexd n) = n + 1 := by decide

omit hd in
theorem piece_esc (c : Char) : Piece c (Quoted.esc c) := by
  unfold Quoted.esc
  by_cases h1 : c = '\\'
  · subst h1; exact .short '\\' (by decide)
  rw [ite_eq_right h1]
  by_cases h2 : c = '"'
  · subst h2; exact .short '"' (by decide)
  rw [ite_eq_right h2]
  by_cases h3 : c = '\n'
  · subst h3; exact .short 'n' (by decide)
  rw [ite_eq_right h3]
  by_cases h4 : c = '\r'
  · subst h4; exact .short 'r' (by decide)
  rw [ite_eq_right h4]
  by_cases h5 : c.toNat < 32
  · rw [ite_eq_left h5]
    unfold Quoted.control
    have of : ∀ n, c.toNat = n → c = Char.ofNat n := fun n e => by rw [← e, Char.ofNat_toNat]
    by_cases h6 : c.toNat = 8
    · rw [ite_eq_left h6, of 8 h6]; exact .short 'b' (by decide)
    rw [ite_eq_right h6]
    by_cases h7 : c.toNat = 9
    · rw [ite_eq_left h7, of 9 h7]; exact .short 't' (by decide)
    rw [ite_eq_right h7]
    by_cases h8 : c.toNat = 12
    · rw [ite_eq_left h8, of 12 h8]; exact .short 'f' (by decide)
    rw [ite_eq_right h8]
    exact .coded _ _ (by omega) (dig_hexd _ (by omega)) (dig_hexd _ (by omega))
  · rw [ite_eq_right h5]; exact .plain h2 h1

omit hd in
theorem body_esc : ∀ cs : List Char, Body cs (cs.flatMap Quoted.esc)
  | [] => .nil
  | c :: cs => .cons (piece_esc c) (body_esc cs)

omit hd in
/-- A text as quote_str writes it spells that text. -/
theorem spells_quoted (cs : List Char) : Spells (.one .value (.s (String.ofList cs))) (Quoted.quoted cs) := .string (body_esc cs)

/-- WHAT IS QUOTED IS READ BACK AS IT WAS. -/
theorem Den_read_quote (hq : Quoted.QuoteDefs defs) (t : String) :
    Den defs reg (.q #[.s "COMP", .s "json:read", .s "quote_str"]) (.s t) = some (.s t) := by
  refine run2 hd.toDecDefs (Quoted.Den_quote hq t) ?_
  have := Den_read hd (reg := reg) (b := []) (b' := []) (fun _ m => by cases m) (fun _ m => by cases m) (spells_quoted t.toList)
  simpa [Quoted.quote] using this

end
end Core.Json
