import LambdaHost.Core.Seed
import LambdaHost.AlgebraLambda
/-
THE LAMBDA DEFINITIONS THE CORE READS, AND THE ONES IT LEAVES TO THE MU. The core's forms name lambda/base's definitions
where lambda writes them (theta:flatten, theta:member, theta:dedup, theta:keyed, theta:at_key, theta:has_key and what
they call), and the core proves each against its own meaning (Core.Bridge, Core.Dedup, Core.DedupRuns, Core.KeyedRuns). The core also names definitions it proves nothing of:
ntoa, a number as its numeral; value:add, lambda's arithmetic by the type each value carries, decimals exact to
fourteen significant digits; and value:text, a value as the text a table cell holds. The core names value:text_add
for their composition value:text ∘ value:add, a sum's step from two texts to the text of their sum, so that the
decimal between them, whose mantissa may be negative, never has to be a core object. The others are the functions a
predicate may carry (Core.Fn): arithmetic on the numbers two texts spell, a number rounded to a scale, whether a text
starts with another or holds it, whether a text is written in one of five ways a rule about its style asks, two texts
joined, whether the address a text writes lies in a block of addresses, and an instant some units after another, each
answering a text, or the empty sequence where it has no value. They are operations the mu implements, whose programs
need not terminate, so the core takes each on the mu's word, as Backus's algebra takes the meaning of its primitives
(12.2): its meaning in the core is the mu's own run of it over the table holding every definition named here
(givenPrim), read back as an object. What that run answers is proved of the definitions: a sum and an average
(Core.NumberTable), an instant (Core.Dates.shifted), and each test of a text (Core.Said). An aggregate's fold, and a
calculated value's function, is built of them (Core.Aggregate).

Each definition is read from lambda/base, by DEFS_OF, once, here: coreTable holds them all, and the
mu's own primitives and forms are left to the mu. Obj.toV is an object as the mu's value; Obj.ofV? reads an atom or the
empty sequence back.
-/

DEFS_OF("../../../../lambda/base", "theta:append_phi", "theta:keep_eq", "theta:filter_eq", "theta:member",
  "theta:flatten");

DEFS_OF("../../../../lambda/base", "lt", "theta:iota", "theta:push", "theta:push_close", "theta:pushed", "theta:drop",
  "rmap:merge", "rmap:mg_more", "rmap:mg_step", "rmap:mg_end", "rmap:msort", "rmap:mpass", "rmap:mp_more",
  "rmap:mp_step", "rmap:mp_end", "rmap:runs", "rmap:rv_flags", "rmap:rv_starts", "rmap:rv_cut", "rmap:rv_run",
  "rmap:vtext", "system:isnum", "theta:dedup", "theta:dedup_fold", "theta:dedup_sorted");

DEFS_OF("../../../../lambda/base", "theta:past", "theta:leaf", "theta:tree", "theta:node", "theta:keyed",
  "theta:at_key", "theta:has_key");

DEFS_OF("../../../../lambda/base", "ntoa", "system:numtext", "dec:add", "dec:of14", "dec:of", "value:as_dec",
  "value:lexof", "value:dec_lex", "dec:parse", "dec:ms_of", "read:rule_idx", "read:pos1", "read:dropn", "read:firstn",
  "theta:take", "read:kind_int", "read:kind_neg", "read:kind_signed", "read:kind_dval", "dec:neg_ms", "dec:mk", "dec:mod10", "dec:parse_exp",
  "value:exp_parts", "value:unplus", "read:kind_number", "dec:shift", "dec:ten_pow", "value:is_explex",
  "read:kind_isint", "read:rule_isdigits", "charisdigit", "fp:and_all", "value:exp_fits", "read:kind_fits19",
  "value:is_mantlex", "read:kind_isdec", "fp:or2", "value:is_declex", "dec:is", "value:isint",
  "dec:op14", "dec:r14", "dec:digits", "dec:abs", "dec:half", "dec:half2", "dec:up", "dec:mod", "dec:r14b", "dec:op14b",
  "dec:align14", "dec:scale14", "dec:min", "dec:at", "dec:text", "dec:pad", "dec:utext_frac",
  "value:add", "value:text");

DEFS_OF("../../../../lambda/base", "value:plus", "value:numbers", "value:minus", "dec:sub", "dec:sum", "value:times", "dec:mul",
  "dec:mul_sign", "dec:mul_top", "dec:mul_top2", "dec:mul_limbs", "dec:mul_halves", "dec:mul_parts", "value:over",
  "dec:div", "dec:div_sign", "dec:div_round", "dec:div_loop", "dec:div_start", "dec:fdigits", "dec:quot", "dec:div_digits",
  "value:rounded", "dec:round", "text:heads", "text:starts", "text:ends", "text:join", "time:shift", "time:is", "time:is_date",
  "time:is_clock", "time:plus", "time:plus_at", "time:written", "tpl:iso_fmt", "tpl:pad2", "tpl:pad4", "tpl:civil", "tpl:cv5", "tpl:cv4",
  "tpl:cv3", "tpl:cv2", "tpl:cv1", "tpl:imod", "time:secs", "time:days", "time:date",
  "time:zone", "time:past_fraction", "time:in_digits", "dec:ge", "dec:floor", "dec:floor2", "cn:atoi");

DEFS_OF("../../../../lambda/base", "text:contains", "text:within", "text:dashed", "text:marked", "text:marked_line",
  "text:greeted", "text:signed", "text:stop", "text:titled", "text:lines", "text:words", "text:pieces", "text:cut", "theta:stream", "fp:or_all",
  "chardown", "charisup", "charmap:pick", "chardown:pairs");

DEFS_OF("../../../../lambda/base", "said:step", "said:read", "said:spaced", "said:bare", "said:unasked", "said:wording", "said:marks", "said:at", "said:value", "said:open", "said:count", "said:answers");

DEFS_OF("../../../../lambda/base", "net:in_block", "net:address", "net:host", "net:colons", "net:quad", "net:digits",
  "net:hextet", "net:groups", "net:alldigits", "net:bits16", "net:upto_empty", "text:tail");

DEFS_OF("../../../../lambda/base", "strdown", "text:ascii", "net:labels", "net:inet", "net:horner", "net:numbered",
  "net:radix", "net:number", "net:octet", "net:last", "net:joined", "net:bits32", "net:mapped", "net:filled",
  "net:spaceless", "net:until", "net:unslashed", "net:authority", "net:after_colon", "net:unported", "net:decoded",
  "net:undone", "net:said", "net:block", "theta:keep_named", "theta:find_desc", "quote_str", "quote_str:esc",
  "quote_str:ctl", "quote_str:ctls");

DEFS_OF("../../../../lambda/base", "dec:sqrt_digit", "dec:sqrt_put", "dec:sqrt_step", "dec:sqrt_loop", "dec:sqrt_fin", "dec:sqrt",
  "dec:sqrt_of", "dec:sqrt_start", "dec:sqrt_f", "dec:sqrt_f0", "dec:sqrt_pairs", "value:root", "value:power", "value:powered",
  "dec:power", "dec:power_by", "dec:power_sq");

DEFS_OF("../../../../lambda/base", "MADE", "file:read", "file:among", "file:at", "file:put", "file:drop");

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

/-- An atom of the mu's as a core object: a text an atom, a number of at least 0 a number, and the empty sequence, which
is an atom too (Backus 11.2.1). -/
def Obj.ofV? : V → Option Obj
  | .s s => some (.a s)
  | .n k => if 0 ≤ k then some (.n k.toNat) else none
  | .q xs => if xs.isEmpty then some (.q []) else none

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
  | q xs =>
    simp only [Obj.ofV?] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h
      subst h
      rw [Array.isEmpty_iff.mp hx]
      rfl
    · cases h

/-- Every lambda definition the core names, as lambda writes it: lambda/base's that the core's forms apply and that
theta:dedup and the keyed lookup call, and the definitions the core leaves to the mu with those they call. -/
def coreTable : Defs :=
  ({} : Defs) |>.insert "MADE" L.MADE |>.insert "file:read" L.«file:read» |>.insert "file:among" L.«file:among»
    |>.insert "file:at" L.«file:at» |>.insert "file:put" L.«file:put» |>.insert "file:drop" L.«file:drop»
    |>.insert "CONS" L.CONS |>.insert "CONST" L.CONST |>.insert "theta:append_phi" L.«theta:append_phi»
    |>.insert "theta:keep_eq" L.«theta:keep_eq»
    |>.insert "theta:filter_eq" L.«theta:filter_eq» |>.insert "theta:member" L.«theta:member»
    |>.insert "theta:flatten" L.«theta:flatten» |>.insert "lt" L.«lt» |>.insert "theta:iota" L.«theta:iota»
    |>.insert "theta:push" L.«theta:push»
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
    |>.insert "read:kind_neg" L.«read:kind_neg» |>.insert "read:kind_signed" L.«read:kind_signed»
    |>.insert "read:kind_dval" L.«read:kind_dval» |>.insert "dec:neg_ms" L.«dec:neg_ms» |>.insert "dec:mk" L.«dec:mk»
    |>.insert "dec:mod10" L.«dec:mod10» |>.insert "dec:parse_exp" L.«dec:parse_exp»
    |>.insert "value:exp_parts" L.«value:exp_parts» |>.insert "value:unplus" L.«value:unplus»
    |>.insert "read:kind_number" L.«read:kind_number» |>.insert "dec:shift" L.«dec:shift»
    |>.insert "dec:ten_pow" L.«dec:ten_pow» |>.insert "value:is_explex" L.«value:is_explex»
    |>.insert "read:kind_isint" L.«read:kind_isint» |>.insert "read:rule_isdigits" L.«read:rule_isdigits»
    |>.insert "charisdigit" L.«charisdigit» |>.insert "fp:and_all" L.«fp:and_all»
    |>.insert "value:exp_fits" L.«value:exp_fits» |>.insert "read:kind_fits19" L.«read:kind_fits19»
    |>.insert "value:is_mantlex" L.«value:is_mantlex» |>.insert "read:kind_isdec" L.«read:kind_isdec»
    |>.insert "fp:or2" L.«fp:or2»
    |>.insert "value:is_declex" L.«value:is_declex» |>.insert "dec:is" L.«dec:is»
    |>.insert "value:isint" L.«value:isint» |>.insert "dec:op14" L.«dec:op14» |>.insert "dec:r14" L.«dec:r14»
    |>.insert "dec:digits" L.«dec:digits» |>.insert "dec:abs" L.«dec:abs» |>.insert "dec:half" L.«dec:half»
    |>.insert "dec:half2" L.«dec:half2» |>.insert "dec:mod" L.«dec:mod» |>.insert "dec:r14b" L.«dec:r14b»
    |>.insert "dec:op14b" L.«dec:op14b» |>.insert "dec:align14" L.«dec:align14» |>.insert "dec:scale14" L.«dec:scale14»
    |>.insert "dec:min" L.«dec:min» |>.insert "dec:at" L.«dec:at» |>.insert "value:text" L.«value:text»
    |>.insert "dec:text" L.«dec:text» |>.insert "dec:pad" L.«dec:pad»
    |>.insert "dec:utext_frac" L.«dec:utext_frac»
    |>.insert "theta:past" L.«theta:past» |>.insert "theta:leaf" L.«theta:leaf» |>.insert "theta:tree" L.«theta:tree»
    |>.insert "theta:node" L.«theta:node» |>.insert "theta:keyed" L.«theta:keyed»
    |>.insert "theta:at_key" L.«theta:at_key» |>.insert "theta:has_key" L.«theta:has_key»
    |>.insert "value:plus" L.«value:plus» |>.insert "value:numbers" L.«value:numbers»
    |>.insert "value:minus" L.«value:minus» |>.insert "dec:sub" L.«dec:sub» |>.insert "dec:sum" L.«dec:sum» |>.insert "value:times" L.«value:times»
    |>.insert "dec:mul" L.«dec:mul» |>.insert "dec:mul_sign" L.«dec:mul_sign» |>.insert "dec:mul_top" L.«dec:mul_top»
    |>.insert "dec:mul_top2" L.«dec:mul_top2» |>.insert "dec:mul_limbs" L.«dec:mul_limbs»
    |>.insert "dec:mul_halves" L.«dec:mul_halves» |>.insert "dec:mul_parts" L.«dec:mul_parts»
    |>.insert "value:over" L.«value:over» |>.insert "dec:div" L.«dec:div» |>.insert "dec:div_sign" L.«dec:div_sign»
    |>.insert "dec:div_round" L.«dec:div_round» |>.insert "dec:div_loop" L.«dec:div_loop»
    |>.insert "dec:div_start" L.«dec:div_start» |>.insert "dec:fdigits" L.«dec:fdigits»
    |>.insert "dec:quot" L.«dec:quot» |>.insert "dec:div_digits" L.«dec:div_digits» |>.insert "value:rounded" L.«value:rounded» |>.insert "dec:round" L.«dec:round»
    |>.insert "dec:up" L.«dec:up» |>.insert "text:starts" L.«text:starts»
    |>.insert "text:heads" L.«text:heads» |>.insert "text:ends" L.«text:ends» |>.insert "text:join" L.«text:join»
    |>.insert "time:shift" L.«time:shift» |>.insert "time:is" L.«time:is»
    |>.insert "time:is_date" L.«time:is_date» |>.insert "time:is_clock" L.«time:is_clock»
    |>.insert "time:plus" L.«time:plus» |>.insert "time:plus_at" L.«time:plus_at»
    |>.insert "time:written" L.«time:written» |>.insert "tpl:pad4" L.«tpl:pad4»
    |>.insert "tpl:iso_fmt" L.«tpl:iso_fmt» |>.insert "tpl:pad2" L.«tpl:pad2» |>.insert "tpl:civil" L.«tpl:civil»
    |>.insert "tpl:cv5" L.«tpl:cv5» |>.insert "tpl:cv4" L.«tpl:cv4» |>.insert "tpl:cv3" L.«tpl:cv3»
    |>.insert "tpl:cv2" L.«tpl:cv2» |>.insert "tpl:cv1" L.«tpl:cv1» |>.insert "tpl:imod" L.«tpl:imod»
    |>.insert "time:secs" L.«time:secs» |>.insert "time:days" L.«time:days» |>.insert "time:date" L.«time:date»
    |>.insert "time:zone" L.«time:zone» |>.insert "time:past_fraction" L.«time:past_fraction»
    |>.insert "time:in_digits" L.«time:in_digits» |>.insert "dec:ge" L.«dec:ge»
    |>.insert "dec:floor" L.«dec:floor» |>.insert "dec:floor2" L.«dec:floor2»
    |>.insert "cn:atoi" L.«cn:atoi» |>.insert "text:contains" L.«text:contains»
    |>.insert "text:within" L.«text:within» |>.insert "text:dashed" L.«text:dashed»
    |>.insert "text:marked" L.«text:marked» |>.insert "text:marked_line" L.«text:marked_line»
    |>.insert "text:greeted" L.«text:greeted» |>.insert "text:signed" L.«text:signed»
    |>.insert "text:stop" L.«text:stop» |>.insert "text:titled" L.«text:titled» |>.insert "text:lines" L.«text:lines»
    |>.insert "text:words" L.«text:words» |>.insert "text:pieces" L.«text:pieces» |>.insert "text:cut" L.«text:cut»
    |>.insert "theta:stream" L.«theta:stream» |>.insert "fp:or_all" L.«fp:or_all»
    |>.insert "chardown" L.«chardown» |>.insert "charisup" L.«charisup» |>.insert "charmap:pick" L.«charmap:pick»
    |>.insert "chardown:pairs" L.«chardown:pairs» |>.insert "net:in_block" L.«net:in_block»
    |>.insert "net:address" L.«net:address» |>.insert "net:host" L.«net:host» |>.insert "net:colons" L.«net:colons»
    |>.insert "net:quad" L.«net:quad» |>.insert "net:digits" L.«net:digits» |>.insert "net:hextet" L.«net:hextet»
    |>.insert "net:groups" L.«net:groups» |>.insert "net:alldigits" L.«net:alldigits»
    |>.insert "net:bits16" L.«net:bits16»
    |>.insert "net:upto_empty" L.«net:upto_empty» |>.insert "text:tail" L.«text:tail»
    |>.insert "strdown" L.«strdown» |>.insert "text:ascii" L.«text:ascii» |>.insert "net:labels" L.«net:labels»
    |>.insert "net:inet" L.«net:inet» |>.insert "net:horner" L.«net:horner» |>.insert "net:numbered" L.«net:numbered»
    |>.insert "net:radix" L.«net:radix» |>.insert "net:number" L.«net:number» |>.insert "net:octet" L.«net:octet»
    |>.insert "net:last" L.«net:last» |>.insert "net:joined" L.«net:joined» |>.insert "net:bits32" L.«net:bits32»
    |>.insert "net:mapped" L.«net:mapped» |>.insert "net:filled" L.«net:filled»
    |>.insert "net:spaceless" L.«net:spaceless» |>.insert "net:until" L.«net:until»
    |>.insert "net:unslashed" L.«net:unslashed» |>.insert "net:authority" L.«net:authority»
    |>.insert "net:after_colon" L.«net:after_colon» |>.insert "net:unported" L.«net:unported»
    |>.insert "net:decoded" L.«net:decoded» |>.insert "net:undone" L.«net:undone» |>.insert "net:said" L.«net:said»
    |>.insert "net:block" L.«net:block» |>.insert "theta:keep_named" L.«theta:keep_named»
    |>.insert "theta:find_desc" L.«theta:find_desc» |>.insert "quote_str" L.«quote_str»
    |>.insert "quote_str:esc" L.«quote_str:esc» |>.insert "quote_str:ctl" L.«quote_str:ctl»
    |>.insert "quote_str:ctls" L.«quote_str:ctls»
    |>.insert "dec:sqrt_digit" L.«dec:sqrt_digit» |>.insert "dec:sqrt_put" L.«dec:sqrt_put»
    |>.insert "dec:sqrt_step" L.«dec:sqrt_step» |>.insert "dec:sqrt_loop" L.«dec:sqrt_loop»
    |>.insert "dec:sqrt_fin" L.«dec:sqrt_fin» |>.insert "dec:sqrt" L.«dec:sqrt»
    |>.insert "dec:sqrt_of" L.«dec:sqrt_of» |>.insert "dec:sqrt_start" L.«dec:sqrt_start»
    |>.insert "dec:sqrt_f" L.«dec:sqrt_f» |>.insert "dec:sqrt_f0" L.«dec:sqrt_f0»
    |>.insert "dec:sqrt_pairs" L.«dec:sqrt_pairs» |>.insert "value:root" L.«value:root»
    |>.insert "value:power" L.«value:power» |>.insert "value:powered" L.«value:powered»
    |>.insert "dec:power" L.«dec:power» |>.insert "dec:power_by" L.«dec:power_by»
    |>.insert "dec:power_sq" L.«dec:power_sq»
    |>.insert "said:step" L.«said:step» |>.insert "said:read" L.«said:read» |>.insert "said:spaced" L.«said:spaced» |>.insert "said:bare" L.«said:bare»
    |>.insert "said:unasked" L.«said:unasked» |>.insert "said:wording" L.«said:wording» |>.insert "said:marks" L.«said:marks»
    |>.insert "said:at" L.«said:at» |>.insert "said:value" L.«said:value» |>.insert "said:open" L.«said:open»
    |>.insert "said:count" L.«said:count» |>.insert "said:answers" L.«said:answers»

/-- The definitions the core leaves to the mu. -/
def givenNames : List String :=
  ["ntoa", "value:text", "value:text_add", "value:plus", "value:minus", "value:times", "value:over", "value:rounded",
    "value:root", "value:power",
    "text:starts", "text:ends", "text:join", "time:shift", "text:contains", "text:dashed", "text:marked", "text:greeted",
    "text:signed", "text:titled", "net:in_block", "said:wording", "said:value", "said:open", "said:count", "said:answers"]

/-- A definition the core leaves to the mu, as the mu's value: the lambda name, or for value:text_add the composition
it names. -/
def givenV : String → V
  | "value:text_add" => .q #[.s "COMP", .s "value:text", .s "value:add"]
  | p => .s p

/-- The depth of application a run of a definition the core leaves to the mu is given: past it, the run answers ⊥. -/
def givenFuel : Nat := 2 ^ 20

/-- A definition the core leaves to the mu, applied: the mu's run of it over coreTable, its answer read back as an
atom or the empty sequence, ⊥ where the run errs, passes givenFuel, or answers neither. -/
def givenPrim (p : String) (x : Obj) : Option Obj :=
  (den coreTable (fun _ => none) givenFuel (givenV p) x.toV).bind Obj.ofV?

end Core
