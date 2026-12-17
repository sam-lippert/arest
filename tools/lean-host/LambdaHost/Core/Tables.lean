import LambdaHost.Core.Seed
import LambdaHost.AlgebraLambda
/-
THE LAMBDA DEFINITIONS THE CORE READS, AND THE ONES IT LEAVES TO THE MU. The core's forms name lambda/base's definitions
where lambda writes them (theta:flatten, theta:member, theta:dedup, theta:keyed, theta:at_key, theta:has_key and what
they call), and the core proves each against its own meaning (Core.Bridge, Core.Dedup, Core.DedupRuns, Core.KeyedRuns). The core also names three definitions it proves nothing of:
ntoa, a number as its numeral; value:add, lambda's arithmetic by the type each value carries, decimals exact to
fourteen significant digits; and value:text, a value as the text a table cell holds. The core names value:text_add
for their composition value:text ∘ value:add, a sum's step from two texts to the text of their sum, so that the
decimal between them, whose mantissa may be negative, never has to be a core object. They are operations the mu
implements, whose programs need not terminate, so the core takes each on the mu's word, as Backus's algebra takes the
meaning of its primitives (12.2): its meaning in the core is the mu's own run of it over the table holding every
definition named here (givenPrim), read back as an object, and no theorem of the core says what it is. An aggregate's
fold is built of them (Core.Aggregate).

Each definition is read from the lambda file that writes it, by DEFS_OF, once, here: coreTable holds them all, and the
mu's own primitives and forms are left to the mu. Obj.toV is an object as the mu's value; Obj.ofV? reads an atom back.
-/

DEFS_OF("../../../../lambda/base", "theta:append_phi", "theta:keep_eq", "theta:filter_eq", "theta:member",
  "theta:flatten");

DEFS_OF("../../../../lambda/base", "lt", "theta:iota", "theta:last", "theta:push", "theta:push_close", "theta:pushed",
  "theta:drop", "rmap:merge", "rmap:mg_more", "rmap:mg_step", "rmap:mg_end", "rmap:msort", "rmap:mpass", "rmap:mp_more",
  "rmap:mp_step", "rmap:mp_end", "rmap:runs", "rmap:rv_flags", "rmap:rv_starts", "rmap:rv_cut", "rmap:rv_run",
  "rmap:vtext", "system:isnum", "theta:dedup", "theta:dedup_fold", "theta:dedup_sorted");

DEFS_OF("../../../../lambda/base", "theta:pows", "theta:keyed", "theta:below", "theta:at_text", "theta:at_key",
  "theta:has_text", "theta:has_key");

DEFS_OF("../../../../lambda/base", "ntoa", "system:numtext", "dec:add", "dec:of14", "dec:of", "value:as_dec",
  "value:lexof", "value:dec_lex", "dec:parse", "dec:ms_of", "read:rule_idx", "read:pos1", "read:dropn", "read:firstn",
  "theta:take", "read:kind_int", "read:kind_dval", "dec:neg_ms", "dec:mk", "dec:mod10", "dec:parse_exp",
  "value:exp_parts", "value:unplus", "read:kind_number", "dec:shift", "dec:ten_pow", "value:is_explex",
  "read:kind_isint", "read:rule_isdigits", "charisdigit", "fp:and_all", "read:kind_fits", "read:kind_fits19",
  "value:is_mantlex", "read:kind_isdec", "read:kind_ndigits", "fp:or2", "value:is_declex", "dec:is", "value:isint",
  "dec:op14", "dec:r14", "dec:digits", "dec:abs", "dec:half", "dec:half2", "dec:mod", "dec:r14b", "dec:op14b",
  "dec:align14", "dec:scale14", "dec:min", "dec:at", "dec:text", "dec:utext", "dec:pad", "dec:utext_frac");
DEFS_OF("../../../../lambda/facts", "value:add", "value:text");

namespace Core
open Mu Algebra

mutual
/-- An object as the hosts' value. -/
def Obj.toV : Obj → V
  | .a s => .s s
  | .n k => .n k
  | .q xs => .q (Obj.toVL xs).toArray
/-- A list of objects as values. -/
def Obj.toVL : List Obj → List V
  | [] => []
  | x :: xs => x.toV :: Obj.toVL xs
end

/-- An atom of the mu's as a core object: a text an atom, a number of at least 0 a number. -/
def Obj.ofV? : V → Option Obj
  | .s s => some (.a s)
  | .n k => if 0 ≤ k then some (.n k.toNat) else none
  | _ => none

theorem Obj.toV_ofV? {w : V} {v : Obj} (h : Obj.ofV? w = some v) : v.toV = w := by
  cases w with
  | s s => simp only [Obj.ofV?, Option.some.injEq] at h; subst h; rfl
  | n k =>
    simp only [Obj.ofV?] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [Obj.toV]
      congr 1
      omega
    · cases h
  | _ => simp [Obj.ofV?] at h

/-- Every lambda definition the core names, as lambda writes it: lambda/base's that the core's forms apply and that
theta:dedup and the keyed lookup call, and the definitions the core leaves to the mu with those they call. -/
def coreTable : Defs :=
  ({} : Defs) |>.insert "CONS" L.CONS |>.insert "CONST" L.CONST |>.insert "theta:append_phi" L.«theta:append_phi»
    |>.insert "theta:keep_eq" L.«theta:keep_eq»
    |>.insert "theta:filter_eq" L.«theta:filter_eq» |>.insert "theta:member" L.«theta:member»
    |>.insert "theta:flatten" L.«theta:flatten» |>.insert "lt" L.«lt» |>.insert "theta:iota" L.«theta:iota»
    |>.insert "theta:last" L.«theta:last» |>.insert "theta:push" L.«theta:push»
    |>.insert "theta:push_close" L.«theta:push_close» |>.insert "theta:pushed" L.«theta:pushed»
    |>.insert "theta:drop" L.«theta:drop» |>.insert "rmap:merge" L.«rmap:merge»
    |>.insert "rmap:mg_more" L.«rmap:mg_more» |>.insert "rmap:mg_step" L.«rmap:mg_step»
    |>.insert "rmap:mg_end" L.«rmap:mg_end» |>.insert "rmap:msort" L.«rmap:msort» |>.insert "rmap:mpass" L.«rmap:mpass»
    |>.insert "rmap:mp_more" L.«rmap:mp_more» |>.insert "rmap:mp_step" L.«rmap:mp_step»
    |>.insert "rmap:mp_end" L.«rmap:mp_end» |>.insert "rmap:runs" L.«rmap:runs»
    |>.insert "rmap:rv_flags" L.«rmap:rv_flags» |>.insert "rmap:rv_starts" L.«rmap:rv_starts»
    |>.insert "rmap:rv_cut" L.«rmap:rv_cut» |>.insert "rmap:rv_run" L.«rmap:rv_run»
    |>.insert "rmap:vtext" L.«rmap:vtext» |>.insert "system:isnum" L.«system:isnum»
    |>.insert "theta:dedup" L.«theta:dedup» |>.insert "theta:dedup_fold" L.«theta:dedup_fold»
    |>.insert "theta:dedup_sorted" L.«theta:dedup_sorted» |>.insert "ntoa" L.«ntoa»
    |>.insert "system:numtext" L.«system:numtext» |>.insert "value:add" L.«value:add» |>.insert "dec:add" L.«dec:add»
    |>.insert "dec:of14" L.«dec:of14» |>.insert "dec:of" L.«dec:of» |>.insert "value:as_dec" L.«value:as_dec»
    |>.insert "value:lexof" L.«value:lexof» |>.insert "value:dec_lex" L.«value:dec_lex»
    |>.insert "dec:parse" L.«dec:parse» |>.insert "dec:ms_of" L.«dec:ms_of» |>.insert "read:rule_idx" L.«read:rule_idx»
    |>.insert "read:pos1" L.«read:pos1» |>.insert "read:dropn" L.«read:dropn» |>.insert "read:firstn" L.«read:firstn»
    |>.insert "theta:take" L.«theta:take» |>.insert "read:kind_int" L.«read:kind_int»
    |>.insert "read:kind_dval" L.«read:kind_dval» |>.insert "dec:neg_ms" L.«dec:neg_ms» |>.insert "dec:mk" L.«dec:mk»
    |>.insert "dec:mod10" L.«dec:mod10» |>.insert "dec:parse_exp" L.«dec:parse_exp»
    |>.insert "value:exp_parts" L.«value:exp_parts» |>.insert "value:unplus" L.«value:unplus»
    |>.insert "read:kind_number" L.«read:kind_number» |>.insert "dec:shift" L.«dec:shift»
    |>.insert "dec:ten_pow" L.«dec:ten_pow» |>.insert "value:is_explex" L.«value:is_explex»
    |>.insert "read:kind_isint" L.«read:kind_isint» |>.insert "read:rule_isdigits" L.«read:rule_isdigits»
    |>.insert "charisdigit" L.«charisdigit» |>.insert "fp:and_all" L.«fp:and_all»
    |>.insert "read:kind_fits" L.«read:kind_fits» |>.insert "read:kind_fits19" L.«read:kind_fits19»
    |>.insert "value:is_mantlex" L.«value:is_mantlex» |>.insert "read:kind_isdec" L.«read:kind_isdec»
    |>.insert "read:kind_ndigits" L.«read:kind_ndigits» |>.insert "fp:or2" L.«fp:or2»
    |>.insert "value:is_declex" L.«value:is_declex» |>.insert "dec:is" L.«dec:is»
    |>.insert "value:isint" L.«value:isint» |>.insert "dec:op14" L.«dec:op14» |>.insert "dec:r14" L.«dec:r14»
    |>.insert "dec:digits" L.«dec:digits» |>.insert "dec:abs" L.«dec:abs» |>.insert "dec:half" L.«dec:half»
    |>.insert "dec:half2" L.«dec:half2» |>.insert "dec:mod" L.«dec:mod» |>.insert "dec:r14b" L.«dec:r14b»
    |>.insert "dec:op14b" L.«dec:op14b» |>.insert "dec:align14" L.«dec:align14» |>.insert "dec:scale14" L.«dec:scale14»
    |>.insert "dec:min" L.«dec:min» |>.insert "dec:at" L.«dec:at» |>.insert "value:text" L.«value:text»
    |>.insert "dec:text" L.«dec:text» |>.insert "dec:utext" L.«dec:utext» |>.insert "dec:pad" L.«dec:pad»
    |>.insert "dec:utext_frac" L.«dec:utext_frac»
    |>.insert "theta:pows" L.«theta:pows» |>.insert "theta:keyed" L.«theta:keyed» |>.insert "theta:below" L.«theta:below»
    |>.insert "theta:at_text" L.«theta:at_text» |>.insert "theta:at_key" L.«theta:at_key»
    |>.insert "theta:has_text" L.«theta:has_text» |>.insert "theta:has_key" L.«theta:has_key»

/-- The definitions the core leaves to the mu. -/
def givenNames : List String := ["ntoa", "value:text", "value:text_add"]

/-- A definition the core leaves to the mu, as the mu's value: the lambda name, or for value:text_add the composition
it names. -/
def givenV : String → V
  | "value:text_add" => .q #[.s "COMP", .s "value:text", .s "value:add"]
  | p => .s p

/-- The depth of application a run of a definition the core leaves to the mu is given: past it, the run answers ⊥. -/
def givenFuel : Nat := 2 ^ 20

/-- A definition the core leaves to the mu, applied: the mu's run of it over coreTable, its answer read back as an
atom, ⊥ where the run errs, passes givenFuel, or answers no atom. -/
def givenPrim (p : String) (x : Obj) : Option Obj :=
  (den coreTable (fun _ => none) givenFuel (givenV p) x.toV).bind Obj.ofV?

end Core
