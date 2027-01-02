import LambdaHost.Core.NumberTable
import LambdaHost.Core.AddressBlocks
import LambdaHost.Core.Quoted
import LambdaHost.Core.Sentences
/-
WHAT THE PROOFS ABOUT TEXTS AND ADDRESSES ASSUME, LAMBDA/BASE HAS: each definition that they rest on, looked up in the core's table, which holds
lambda/base's as they are written.
-/
namespace Core
open Mu Algebra Theta

set_option maxRecDepth 8000 in
private theorem texts1 :
    coreTable["charisup"]? = some L.«charisup» ∧
    coreTable["charmap:pick"]? = some L.«charmap:pick» ∧
    coreTable["chardown:pairs"]? = some L.«chardown:pairs» ∧
    coreTable["chardown"]? = some L.«chardown» ∧
    coreTable["strdown"]? = some L.«strdown» := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts2 :
    coreTable["text:contains"]? = some L.«text:contains» ∧
    coreTable["text:within"]? = some L.«text:within» ∧
    coreTable["text:words"]? = some L.«text:words» ∧
    coreTable["text:lines"]? = some L.«text:lines» ∧
    coreTable["text:stop"]? = some L.«text:stop» ∧
    coreTable["text:marked_line"]? = some L.«text:marked_line» ∧
    coreTable["text:dashed"]? = some L.«text:dashed» ∧
    coreTable["text:signed"]? = some L.«text:signed» ∧
    coreTable["text:marked"]? = some L.«text:marked» ∧
    coreTable["text:ascii"]? = some L.«text:ascii» ∧
    coreTable["text:greeted"]? = some L.«text:greeted» ∧
    coreTable["text:titled"]? = some L.«text:titled» ∧
    coreTable["fp:or_all"]? = some L.«fp:or_all» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts3 :
    coreTable["net:bits16"]? = some L.«net:bits16» ∧
    coreTable["net:digits"]? = some L.«net:digits» ∧
    coreTable["net:horner"]? = some L.«net:horner» ∧
    coreTable["net:numbered"]? = some L.«net:numbered» ∧
    coreTable["net:radix"]? = some L.«net:radix» ∧
    coreTable["net:number"]? = some L.«net:number» ∧
    coreTable["net:octet"]? = some L.«net:octet» ∧
    coreTable["net:last"]? = some L.«net:last» ∧
    coreTable["net:joined"]? = some L.«net:joined» ∧
    coreTable["net:bits32"]? = some L.«net:bits32» ∧
    coreTable["net:mapped"]? = some L.«net:mapped» ∧
    coreTable["net:quad"]? = some L.«net:quad» ∧
    coreTable["net:labels"]? = some L.«net:labels» ∧
    coreTable["net:inet"]? = some L.«net:inet» ∧
    coreTable["net:hextet"]? = some L.«net:hextet» ∧
    coreTable["net:groups"]? = some L.«net:groups» ∧
    coreTable["net:upto_empty"]? = some L.«net:upto_empty» ∧
    coreTable["net:filled"]? = some L.«net:filled» ∧
    coreTable["net:colons"]? = some L.«net:colons» ∧
    coreTable["net:address"]? = some L.«net:address» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts4 :
    coreTable["net:spaceless"]? = some L.«net:spaceless» ∧
    coreTable["net:until"]? = some L.«net:until» ∧
    coreTable["net:unslashed"]? = some L.«net:unslashed» ∧
    coreTable["net:authority"]? = some L.«net:authority» ∧
    coreTable["net:after_colon"]? = some L.«net:after_colon» ∧
    coreTable["net:unported"]? = some L.«net:unported» ∧
    coreTable["net:decoded"]? = some L.«net:decoded» ∧
    coreTable["net:undone"]? = some L.«net:undone» ∧
    coreTable["net:host"]? = some L.«net:host» ∧
    coreTable["net:said"]? = some L.«net:said» ∧
    coreTable["net:block"]? = some L.«net:block» ∧
    coreTable["net:in_block"]? = some L.«net:in_block» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts5 :
    coreTable["quote_str"]? = some L.«quote_str» ∧
    coreTable["quote_str:esc"]? = some L.«quote_str:esc» ∧
    coreTable["quote_str:ctl"]? = some L.«quote_str:ctl» ∧
    coreTable["quote_str:ctls"]? = some L.«quote_str:ctls» := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts6 :
    coreTable["said:step"]? = some L.«said:step» ∧
    coreTable["said:read"]? = some L.«said:read» ∧
    coreTable["said:spaced"]? = some L.«said:spaced» ∧
    coreTable["said:bare"]? = some L.«said:bare» ∧
    coreTable["said:unasked"]? = some L.«said:unasked» ∧
    coreTable["said:wording"]? = some L.«said:wording» ∧
    coreTable["said:marks"]? = some L.«said:marks» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem texts7 :
    coreTable["said:at"]? = some L.«said:at» ∧
    coreTable["said:value"]? = some L.«said:value» ∧
    coreTable["said:open"]? = some L.«said:open» ∧
    coreTable["said:count"]? = some L.«said:count» ∧
    coreTable["said:answers"]? = some L.«said:answers» ∧
    coreTable["ntoa"]? = some L.«ntoa» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

section
variable {defs : Defs} (h : OnBase defs)
include h

set_option maxRecDepth 8000 in
theorem OnBase.reversing : defs["reverse"]? = none := ext_none h (by core_get) (.inr (.inr rfl))

set_option maxRecDepth 8000 in
theorem OnBase.endDefs : Theta.EndDefs defs :=
  { toDedupDefs := h.dedupDefs, onBase := h, reverse := h.reversing, heads := ext_some h (by core_get), starts := ext_some h (by core_get),
    ends := ext_some h (by core_get) }

set_option maxRecDepth 8000 in
theorem OnBase.pieceDefs : Theta.TextDefs defs :=
  { toDedupDefs := h.dedupDefs, reverse := h.reversing, pieces := ext_some h (by core_get),
    cut_ := ext_some h (by core_get), stream := ext_some h (by core_get) }

set_option maxRecDepth 8000 in
theorem OnBase.findDefs : Theta.FindDefs defs :=
  { toDedupDefs := h.dedupDefs, keep_named := ext_some h (by core_get), find_desc := ext_some h (by core_get) }

theorem OnBase.caseDefs : Letters.CaseDefs defs :=
  { toNumDefs := h.numDefs, tests := h.endDefs,
    isup := ext_some h texts1.1, picked := ext_some h texts1.2.1, downs := ext_some h texts1.2.2.1,
    small := ext_some h texts1.2.2.2.1, lower := ext_some h texts1.2.2.2.2 }

theorem OnBase.textDefs : Texts.TextDefs defs :=
  { toCaseDefs := h.caseDefs, cut := h.pieceDefs,
    contains := ext_some h texts2.1, within := ext_some h texts2.2.1, worded := ext_some h texts2.2.2.1,
    lined := ext_some h texts2.2.2.2.1, stopped := ext_some h texts2.2.2.2.2.1, marked_line := ext_some h texts2.2.2.2.2.2.1,
    dashed := ext_some h texts2.2.2.2.2.2.2.1, signs := ext_some h texts2.2.2.2.2.2.2.2.1, marked := ext_some h texts2.2.2.2.2.2.2.2.2.1,
    ascii := ext_some h texts2.2.2.2.2.2.2.2.2.2.1, greeted := ext_some h texts2.2.2.2.2.2.2.2.2.2.2.1, titled := ext_some h texts2.2.2.2.2.2.2.2.2.2.2.2.1,
    or_all := ext_some h texts2.2.2.2.2.2.2.2.2.2.2.2.2 }

theorem OnBase.saidDefs : Sentences.SaidDefs defs :=
  { toTextDefs := h.textDefs,
    one_more := ext_some h texts6.1, reads := ext_some h texts6.2.1, spaces := ext_some h texts6.2.2.1, bare := ext_some h texts6.2.2.2.1, unasked := ext_some h texts6.2.2.2.2.1,
    wording := ext_some h texts6.2.2.2.2.2.1, marks := ext_some h texts6.2.2.2.2.2.2, at_ := ext_some h texts7.1, value := ext_some h texts7.2.1,
    open_ := ext_some h texts7.2.2.1, count := ext_some h texts7.2.2.2.1, answers := ext_some h texts7.2.2.2.2.1, ntoa := ext_some h texts7.2.2.2.2.2 }

theorem OnBase.addressDefs : Addresses.AddressDefs defs :=
  { toTextDefs := h.textDefs,
    bits16 := ext_some h texts3.1, digs := ext_some h texts3.2.1, horner := ext_some h texts3.2.2.1,
    numbered := ext_some h texts3.2.2.2.1, radix := ext_some h texts3.2.2.2.2.1, numeral := ext_some h texts3.2.2.2.2.2.1,
    octet := ext_some h texts3.2.2.2.2.2.2.1, lastly := ext_some h texts3.2.2.2.2.2.2.2.1, joined := ext_some h texts3.2.2.2.2.2.2.2.2.1,
    bits32 := ext_some h texts3.2.2.2.2.2.2.2.2.2.1, mapped := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.1, quad := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.1,
    labels := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.1, inet := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hextet := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    groups := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, upto := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, filled := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    colons := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, address := ext_some h texts3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, spaceless := ext_some h texts4.1,
    until_ := ext_some h texts4.2.1, unslashed := ext_some h texts4.2.2.1, authority := ext_some h texts4.2.2.2.1,
    after_colon := ext_some h texts4.2.2.2.2.1, unported := ext_some h texts4.2.2.2.2.2.1, decoded := ext_some h texts4.2.2.2.2.2.2.1,
    undone := ext_some h texts4.2.2.2.2.2.2.2.1, host := ext_some h texts4.2.2.2.2.2.2.2.2.1, said := ext_some h texts4.2.2.2.2.2.2.2.2.2.1,
    block := ext_some h texts4.2.2.2.2.2.2.2.2.2.2.1, in_block := ext_some h texts4.2.2.2.2.2.2.2.2.2.2.2 }

theorem OnBase.quoteDefs : Quoted.QuoteDefs defs :=
  { toTextDefs := h.textDefs, find := h.findDefs,
    quote := ext_some h texts5.1, esc := ext_some h texts5.2.1, ctl := ext_some h texts5.2.2.1,
    ctls := ext_some h texts5.2.2.2 }

end

/-! ## What a rule's tests of a text answer

A rule's predicate may carry one of these functions (Core.Fn), and the core takes each on the word of the mu's run over its own table (givenPrim). So what
was proved of the definitions says what that run answers, wherever it does. -/

namespace Said

theorem tv_back {v : Obj} {b : Bool} (h : v.toV = Mu.tv b) : v = tv b := by
  cases v with
  | a s => cases b <;> simp only [Obj.toV, Mu.tv, Mu.T, Mu.F, V.s.injEq, tv, T, F, Obj.a.injEq] at h ⊢ <;> simpa using h
  | n k => cases b <;> cases h
  | q xs => cases b <;> cases h

theorem answers {p : String} {x v : Obj} {w : V} (named : givenNames.contains p = true) (own : givenV p = .s p) (run : prim p x = givenPrim p x)
    (d : Den coreTable (fun _ => none) (.s p) x.toV = some w) (h : prim p x = some v) : v.toV = w := by
  have g := den_given (reg := fun _ => none) onBase_core.baseDefs p named x v (by rw [← h, run])
  rw [own] at g
  exact Option.some.inj (g.symm.trans d)

private theorem long {n : Nat} (h : n < 2 ^ 59) : n < 2 ^ 62 := Nat.lt_trans h (by decide)

variable {s t : String} {v : Obj}

/-- `that A starts with B`: the characters of the one open with those of the other. -/
theorem starts (hs : s.toList.length < 2 ^ 59) (h : prim "text:starts" (.q [.a s, .a t]) = some v) : v = tv (t.toList.isPrefixOf s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Den_starts onBase_core.endDefs s t (Nat.lt_trans hs (by decide))) h)

/-- `that A ends with B`. -/
theorem ends (hs : s.toList.length < 2 ^ 59) (h : prim "text:ends" (.q [.a s, .a t]) = some v) : v = tv (t.toList.isSuffixOf s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Den_ends onBase_core.endDefs s t (Nat.lt_trans hs (by decide))) h)

/-- `that A contains B`. -/
theorem contains (hs : s.toList.length < 2 ^ 59) (h : prim "text:contains" (.q [.a s, .a t]) = some v) : v = tv (Texts.within s.toList t.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_contains onBase_core.textDefs s t (long hs)) h)

/-- `that A is dashed`. -/
theorem dashed (hs : s.toList.length < 2 ^ 59) (h : prim "text:dashed" (.a s) = some v) : v = tv (Texts.dashed s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_dashed onBase_core.textDefs s (long hs)) h)

/-- `that A is marked up`. -/
theorem marked (hs : s.toList.length < 2 ^ 59) (h : prim "text:marked" (.a s) = some v) : v = tv (Texts.marked s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_marked onBase_core.textDefs s (long hs)) h)

/-- `that A opens with a greeting line`. -/
theorem greeted (hs : s.toList.length < 2 ^ 59) (h : prim "text:greeted" (.a s) = some v) : v = tv (Texts.greeted s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_greeted onBase_core.textDefs s (long hs)) h)

/-- `that A ends with a closing`. -/
theorem signed (hs : s.toList.length < 2 ^ 59) (h : prim "text:signed" (.a s) = some v) : v = tv (Texts.signed s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_signed onBase_core.textDefs s (long hs)) h)

/-- `that A has a title line`. -/
theorem titled (hs : s.toList.length < 2 ^ 59) (h : prim "text:titled" (.a s) = some v) : v = tv (Texts.titled s.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Texts.Den_titled onBase_core.textDefs s (long hs)) h)

/-- `that A is in address block B`: the address that the one writes, or the host of the URL it is, has the first bits of the block. -/
theorem in_block (hs : s.toList.length < 2 ^ 59) (ht : t.toList.length < 2 ^ 59) (h : prim "net:in_block" (.q [.a s, .a t]) = some v) :
    v = tv (Addresses.inBlock s.toList t.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (by
    have := Addresses.Den_in_block onBase_core.addressDefs (reg := fun _ => none) s.toList t.toList hs ht
    rwa [String.ofList_toList, String.ofList_toList] at this) h)

/-- A text that is there or not, as a rule has it: nothing where there is none. -/
def told : Option (List Char) → Obj
  | some w => .a (String.ofList w)
  | none => .q []

theorem told_back {v : Obj} {o : Option (List Char)} (h : v.toV = Sentences.told o) : v = told o := by
  cases o with
  | some w =>
    cases v with
    | a r => exact congrArg Obj.a (V.s.inj h)
    | n k => cases h
    | q l => cases h
  | none =>
    cases v with
    | a r => cases h
    | n k => cases h
    | q l =>
      cases l with
      | nil => rfl
      | cons x l => rw [toV_q] at h; cases h

/-- `that Text is the wording of A`: the reading that the sentence A says its fact by, or asks for one. -/
theorem wording (h : prim "said:wording" (.a s) = some v) : v = told (Sentences.wording s.toList) :=
  told_back (answers (by decide) rfl (by simp [prim, givenNames]) (Sentences.Den_wording onBase_core.saidDefs s) h)

/-- `that Value is given at the k-th place in A`. -/
theorem value (k : Nat) (few : (Sentences.marks s.toList).length < 2 ^ 63 - 1) (h : prim "said:value" (.q [.a (toString (k + 1)), .a s]) = some v) :
    v = told ((Sentences.marks s.toList)[k]?).join :=
  told_back (answers (by decide) rfl (by simp [prim, givenNames]) (Sentences.Den_value onBase_core.saidDefs k s few) h)

/-- `that A is open at the k-th place`. -/
theorem left_open (k : Nat) (few : (Sentences.marks s.toList).length < 2 ^ 63 - 1) (h : prim "said:open" (.q [.a (toString (k + 1)), .a s]) = some v) :
    v = tv (decide ((Sentences.marks s.toList)[k]? = some none)) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Sentences.Den_open onBase_core.saidDefs k s few) h)

/-- `that Value is how many places A has`. -/
theorem count (h : prim "said:count" (.a s) = some v) : v = .a (toString (Sentences.marks s.toList).length) := by
  have := answers (by decide) rfl (by simp [prim, givenNames]) (Sentences.Den_count onBase_core.saidDefs s) h
  cases v with
  | a r => exact congrArg Obj.a (V.s.inj this)
  | n k => cases this
  | q l => cases this

/-- `that A answers that B`. -/
theorem answered (h : prim "said:answers" (.q [.a s, .a t]) = some v) : v = tv (Sentences.answers s.toList t.toList) :=
  tv_back (answers (by decide) rfl (by simp [prim, givenNames]) (Sentences.Den_answers onBase_core.saidDefs s t) h)

end Said

end Core
