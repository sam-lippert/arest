import LambdaHost.Core.SpelledTable
import LambdaHost.Rules
import LambdaHost.Text
/-
Writes the suite each host's evaluator is held to: applications f:x, each with the rule it is a case of (Rules.Means)
and what the mu answers there, a value or ⊥, as Mu.ev answers it over the definitions of lambda/base the core names and
those below. So no expected answer is written by hand for a rule or a primitive, and a host that answers one of them
otherwise, or answers where the mu is ⊥, is found by the case. The operands are every pair of a few values of each kind,
the values where hosts' own types differ among them: numbers at the ends of 64 bits, the empty text, characters past 16
bits and characters another language takes for white space.

A function only the platform gives has no rule but its own (Rules.Means.registered). registered states what each answers
in the words its host row declares it in (metamodel/resolution.md): a value where that is a function of its operand, and
⊥ where the operand is not one it takes. The database is the suite's own store.

What a request of an app's pages asks and is answered, and which verbs hold the writer, every host takes from lambda/base
(the http: definitions, host:holds), so those are applied too: to headers, to a body of each shape that a request may have,
and to each of these with one part left out, emptied or made a sequence (spoilt).

Decimals are calculated by lambda/base alone (Core/Decimals.lean and the three files after it prove what each operation
answers), so each operation is asked of pairs of decimals whose sizes and scales are far apart, where a product or a
power of ten would pass 64 bits, and each reader of a number is asked of numerals of every form (reckoned).
The definitions of time are asked of dates and instants that the calendar has and of ones that it hasn't (dated).
Those of letters and texts are asked of characters on both sides of the alphabet's ends (lettered), of lines as a letter has them (styled), and of sentences that say facts (sentenced),
those of addresses of URLs that write one host in many ways (addressed), json:read of texts that are JSON and ones that come near to it (jsons),
the steps of the design procedure of example facts (designed), and the laws of the algebra of their own witnesses (rewritten).

  AREST_CONFORMANCE=<directory> lake env lean LambdaHost/ConformanceTests.lean

writes app.lam there, which a host serves as it serves an app beside an empty store.db, the verb case_<i> answering the
i-th application, and cases.json, the cases in order: the rule, the application as text and the answer, a JSON value in
a list or an empty list where there is none. tests/evaluator.py asks each host for each of them.
-/
DEFS_OF("../../../lambda/base", "host:holds", "rewrite:witness_pins", "rewrite:witness_apply");
open Mu

namespace Conformance

/-- An application and the rule it is a case of. -/
structure Case where
  rule : String
  f : V
  x : V

def t (s : String) : V := .s s
def i (n : Int) : V := .n n
def q (xs : List V) : V := .q xs.toArray

/-- Texts a host's own strings could order, count or cut otherwise than by their characters. -/
def texts : List V := ["", "a", "A", "ab", "b", "é", "aé", "1", "10", "9", "T", "\uE000", "😀", "\uFFFD"].map t

def numbers : List V := [0, 1, -1, 2, 3, -7, 7, MAX, MIN].map i

/-- Values of each kind: an atom of each, and sequences by their length and their members' kinds. -/
def values : List V :=
  [t "", t "a", t "T", t "F", t "1", i 0, i 1, i (-1), q [], q [t "a"], q [i 1], q [t "a", t "b"], q [q []],
    q [q [], q []], q [q [t "a"], t "b"], q [t "b", q [t "a"]], q [q [t "a", t "b"], q [t "c", t "d"]],
    q [q [t "a", t "b"], q [t "c"]], q [q [t "a"], q [t "b", t "c"]], q [i 1, i 2, i 3],
    q [t "a", q [t "b"], q [t "c"]], q [q [t "b"], t "a", q [t "c"]], q [t "a", t "a"], q [t "T", t "T", t "F"]]

/-- The operands a function of two values is asked: each pair of a few of each kind, and what is no pair. -/
def pairs : List V :=
  let few := [t "a", t "T", i 1, q [], q [t "a"], q [q [t "a"], i 2]]
  (few.flatMap fun a => few.map fun b => q [a, b]) ++
    [t "a", i 1, q [], q [t "a"], q [q [t "a"]], q [i 1, i 2, i 3], q [t "a", t "b", t "c"]]

def cross (as bs : List V) : List V := as.flatMap fun a => bs.map fun b => q [a, b]

/-- lex's texts: its white space and characters that are other languages', the hyphens, the points and the quotes. -/
def phrases : List V :=
  ["", " ", "Each Task1 occurs.", "a\tb\nc\rd\x0Be\x0Cf", "a\u00A0b\u2003c\u0085d", "upper- -adj FORE-- --AFT - --",
    "Status 'In Cart' is 'Placed'.", "an 'open quote", "'a''b' c'd'e", "Ünder ÄÖ 😀3 x12; y.:,", "007 a07 7a"].map t

def cases : List Case := List.flatten [
  -- a number selects
  ([0, -1, 1, 2, 3, 4, MAX, MIN].flatMap fun n => ([t "ab", i 12, q [], q [t "a"], q [t "a", i 2, q []]]).map
    fun x => ⟨"selector", i n, x⟩),
  -- a defined name is its definition, whether the name is asked or its body is
  ([t "case:swap", t "case:twice", t "case:both", t "lt", t "case:made", t "case:unmade"].flatMap fun f =>
    [q [i 1, i 2], q [t "a"], t "a"].map fun x => ⟨"definition", f, x⟩),
  -- a name nothing gives a function: no definition, no primitive, no registration; a numeral as a text is a name
  ([t "case:none", t "", t "1", t "COMP", t "ALPHA", t "T"].flatMap fun f => [t "a", q [t "a"]].map
    fun x => ⟨"unresolved", f, x⟩),
  ([q [t "id", t "a"], q [i 2, q [t "a", t "b"]], q [t "case:swap", q [i 1, i 2]], q [t "case:none", t "a"],
    q [q [t "COMP", t "tl", t "tl"], q [i 1, i 2, i 3]], q [t "apply", q [t "id", t "a"]], q [t "id"], q [], t "id",
    q [t "id", t "a", t "b"], q [q [], t "a"]].map fun x => ⟨"apply", t "apply", x⟩),
  -- the primitives of one value, of two, of numbers, of an order, and those of texts
  (["id", "tl", "atom", "null", "not", "length", "reverse", "trans", "1r", "tlr", "chars", "lex"].flatMap fun p =>
    values.map fun x => ⟨"primitive", t p, x⟩),
  (["apndl", "apndr", "distl", "distr", "cat", "and", "eq", "lt", "le", "ge", "gt", "+", "-", "*", "/",
    "implode"].flatMap
    fun p => pairs.map fun x => ⟨"primitive", t p, x⟩),
  (["+", "-", "*", "/"].flatMap fun p => (cross numbers numbers).map fun x => ⟨"primitive", t p, x⟩),
  (["lt", "le", "ge", "gt"].flatMap fun p => (cross texts texts ++ cross numbers numbers).map
    fun x => ⟨"primitive", t p, x⟩),
  ((cross values values).map fun x => ⟨"primitive", t "eq", x⟩),
  (texts.map fun x => ⟨"primitive", t "chars", x⟩),
  (phrases.map fun x => ⟨"primitive", t "lex", x⟩),
  ([q [t ", ", q [t "a", i 1, i (-1), t ""]], q [t "", q []], q [t "x", q [t "a"]], q [i 0, q [t "a", t "b"]],
    q [q [], q [t "a"]], q [q [], q [t "a", t "b"]], q [t "é", q [t "😀", t "\uE000"]]].map
    fun x => ⟨"primitive", t "implode", x⟩),
  ([q [q [q [i 1, i 2], q [i 3, i 4], q [i 5, i 6]]], q [q [i 1, i 2], q [i 3, i 4], q [i 5, i 6]],
    q [q [i 1], q [i 2, i 3]], q [q [], q [i 1]], q [q [i 1], t "a"]].map fun x => ⟨"primitive", t "trans", x⟩),
  -- a form a defined name controls is that name at <form, operand>, and so is one a number or a form controls
  ([q [t "case:whole", t "a", i 2], q [t "case:whole"], q [t "CONS"], q [t "CONS", i 2, i 1], q [t "CONS", t "tl", i 3],
    q [t "CONST", t "k"], q [t "CONST"], q [t "BU", t "+", i 10], q [t "BU", t "cat", q [t "k"]], q [t "BU",
      t "cat"], q [t "MADE", t "case:maker", t "k"], q [t "MADE", t "case:fails", t "k"], q [t "MADE", t "id"]].flatMap
    fun f => [i 7, q [], q [t "p", t "q"]].map fun x => ⟨"metacomposition", f, x⟩),
  ([q [i 2, t "a"], q [i 1], q [i 3, t "a"], q [q [t "COMP", i 2], t "a"], q [q [t "CONST", t "k"], t "a"], q [q []],
    q []].flatMap
    fun f => [t "a", q [t "p", t "q"]].map fun x => ⟨"controlled", f, x⟩),
  -- a form no rule is for: its name is a primitive's, a registered function's or nobody's
  ([q [t "id", t "a"], q [t "reverse", t "a"], q [t "storage:engine", t "a"], q [t "case:none", t "a"], q [t "T"]].map
    fun f => ⟨"form", f, q [t "p", t "q"]⟩),
  ([q [t "COMP"], q [t "COMP", t "tl"], q [t "COMP", i 1, t "tl"], q [t "COMP", t "case:fails", t "tl"],
    q [t "COMP", q [t "CONST", t "k"], t "case:fails"], q [t "COMP", t "length", t "tl", t "reverse", t "tl"]].flatMap
    fun f => [t "a", q [], q [t "p", t "q"], q [t "p", t "q", t "r"]].map fun x => ⟨"compose", f, x⟩),
  ([q [t "COND", t "id", q [t "CONST", t "y"], q [t "CONST", t "n"]], q [t "COND", t "id", t "case:fails", t "id"],
    q [t "COND", t "id", t "id", t "case:fails"], q [t "COND", t "case:fails", t "id", t "id"], q [t "COND", t "id",
      t "id"],
    q [t "COND", t "id"], q [t "COND"], q [t "COND", t "id", t "id", t "atom", t "case:fails"]].flatMap
    fun f => [t "T", t "F", t "true", i 1, q [], q [t "T"]].map fun x => ⟨"condition", f, x⟩),
  ([q [t "ALPHA", t "tl"], q [t "ALPHA", t "atom"], q [t "ALPHA", t "case:none"], q [t "ALPHA"], q [t "ALPHA", t "id",
    t "tl"]].flatMap
    fun f => [t "a", i 1, q [], q [t "a"], q [q [t "a"], q [t "b", t "c"]], q [q [t "a"], q []], q [q [t "a"],
      t "b"]].map
      fun x => ⟨"applyToAll", f, x⟩),
  ([q [t "INSERT", t "+"], q [t "INSERT", t "-"], q [t "INSERT", t "id"], q [t "INSERT", t "case:none"], q [t "INSERT"],
    q [t "INSERT", i 1], q [t "INSERT", t "apndl"], q [t "INSERT", t "cat"]].flatMap
    fun f => [t "a", i 1, q [], q [i 5], q [t "a"], q [i 1, i 2], q [i 1, i 2, i 4, i 8], q [t "a", t "b",
      q [t "c"]], q [q [t "a"], q []], q [q [t "a", i 1], q [], q [t "b"], q [q []]], q [q [], q [], q []],
      q [t "a", q [t "b"], q [t "c"]], q [q [t "a"], q [t "b"], t "c"]].map
      fun x => ⟨"insert", f, x⟩),
  ([q [t "WHILE", q [t "COMP", t "not", t "null"], t "tl"], q [t "WHILE", t "case:fails", t "id"], q [t "WHILE",
    t "null"],
    q [t "WHILE", t "null", t "case:none"], q [t "WHILE"],
    q [t "WHILE", q [t "COMP", t "gt", q [t "CONS", t "length", q [t "CONST", i 1]]], t "tlr"],
    q [t "WHILE", q [t "CONST", t "yes"], t "tl"]].flatMap
    fun f => [t "a", q [], q [t "a"], q [i 1, i 2, i 3]].map fun x => ⟨"while", f, x⟩),
  -- what a definition holds is what its text says, escapes, signs and lengths included
  ((texts ++ numbers ++ values ++ (["\"", "\\", "a\\\"b", "\n\r\t", "\x00\x01\x1F\x7F", "\u0085\u00A0\u2028\u2029",
    "\uFEFF",
    "\\n", "A(\"x\")", "//", "/* */"].map t) ++ [q ((List.range 300).map fun n : Nat => i n)]).map
    fun x => ⟨"text", q [t "CONST", x], t "a"⟩)]

/-! ## What only the platform answers -/

/-- A text's bytes in base64 (RFC 4648, section 4). -/
def base64 (s : String) : String :=
  let sign (n : Nat) : Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.getD n '='
  let rec go : List UInt8 → List Char
    | [] => []
    | [a] => [sign (a.toNat / 4), sign (a.toNat % 4 * 16), '=', '=']
    | [a, b] => [sign (a.toNat / 4), sign (a.toNat % 4 * 16 + b.toNat / 16), sign (b.toNat % 16 * 4), '=']
    | a :: b :: c :: rest => sign (a.toNat / 4) :: sign (a.toNat % 4 * 16 + b.toNat / 16) ::
        sign (b.toNat % 16 * 4 + c.toNat / 64) :: sign (c.toNat % 64) :: go rest
  String.ofList (go s.toUTF8.toList)

/-- x at scale s, half away from zero: a number is whole, so a scale of 0 or more is x itself. -/
def round (x s : Int) : Int :=
  if s ≥ 0 then x else
    let p : Int := 10 ^ (-s).toNat
    (if x < 0 then -1 else 1) * (((x.natAbs : Int) * 2 + p) / (2 * p)) * p

/-- The SHA-256 of four texts, in hex: of no bytes and of abc (FIPS 180-4's own example), of a digit and of a text past
ASCII. -/
def digests : List (String × String) := [
  ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("1", "6b86b273ff34fce19d6b804eff5a3f5747ada4eaa22f1d49c01e52ddb7875b4b"),
  ("é😀", "1184d1f608158eea09d297565575892231550c403aaa913008d867a97cfd5c76")]

/-- The text a registered function takes: a number is its digits, and a sequence is none. -/
def textOf : V → Except String String
  | .s s => pure s
  | .n n => pure (toString n)
  | .q _ => throw "a sequence where a text belongs"

/-- What a registered function answers that is a function of its operand alone. -/
def reg : Algebra.Reg := fun
  | "round" => some fun
    | .q ⟨.n x :: .n s :: _⟩ => num (round x s)
    | _ => throw "round takes two numbers"
  | "text:base64" => some fun x => do pure (.s (base64 (← textOf x)))
  | "crypt:digest" => some fun x => do
    match digests.lookup (← textOf x) with
    | some d => pure (.s d)
    | none => throw "no digest is stated"
  | "carrier:cells" => some fun x => do
    match Text.file (← textOf x) with
    | some ss => pure (.q (ss.toArray.filterMap fun
      | .def n v => some (.q #[.s "CELL", .s n, v])
      | _ => none))
    | none => throw "carrier:cells takes a text of lambda's grammar"
  | "storage:engine" => some fun _ => pure (.s "sqlite")
  | _ => none

/-- lambda/base's definitions that the cases apply: those that the proofs look up, and which verbs hold the writer. -/
def asking : Defs := (Core.numberNamed ++ [("host:holds", L.«host:holds»), ("BU", L.BU), ("MADE", L.MADE)]).foldl
    (fun d p => d.insert p.1 p.2) Core.spelledTable

def registered : List Case := List.flatten [
  (((cross [i 0, i 5, i 14, i 15, i (-15), i 25, i (-25), i 249, i 250, i MAX, i MIN] [i 0, i 2, i (-1), i (-2),
    i (-19), i (-20)]) ++
    [q [t "5", i (-1)], q [i 5, t "1"], q [i 5], q [], i 5]).map fun x => ⟨"round", t "round", x⟩),
  ((["", "a", "ab", "abc", "é😀", "\x00"].map t ++ [i 1, q [], q [t "a"]]).map fun x => ⟨"text:base64", t "text:base64",
    x⟩),
  ((digests.map (t ·.1) ++ [i 1, q [], q [t "abc"]]).map fun x => ⟨"crypt:digest", t "crypt:digest", x⟩),
  ([t "a", q []].map fun x => ⟨"storage:engine", t "storage:engine", x⟩),
  ((["", "DEF(\"a\", A(\"b\"));",
    "DOC(\"d\");DEF(\"a\", S(N(1), N(-2), PHI()));\nDEF(\"é\", K(A(\"\\\"\\\\\\n\\r\\t\\u00e9\")));",
      "DEF(\"a\", A(\"b\"))", "DEF(\"a\", A(\"b);", "DEF(\"a\", S(A(\"b\"),));", "DEF(\"a\", K(N(1), N(2)));",
        "DEF(\"a\", N(1.5));",
      "DEF(\"a\", N(x));", "DEF(\"a\");", "nonsense", " \r\n\t DEF ( \"a\" , N( 7 ) ) ; ",
        "DEF(\"a\", N(9223372036854775808));",
      "DEF(\"a\", N(-9223372036854775808));"].map t ++ [i 1, q []]).map fun x => ⟨"carrier:cells", t "carrier:cells",
        x⟩)]

/-! ## The requests of an app's pages -/

/-- A value, and each that differs from it in one part at any depth: the part is left out, empty, a number or a sequence. -/
partial def spoilt : V → List V
  | .q xs =>
    let l := xs.toList
    [t "", q []] ++ (List.range l.length).flatMap fun n =>
      q (l.eraseIdx n) :: (spoilt (l.getD n (t ""))).map fun v => q (l.set n v)
  | _ => [t "", t " ", i 7, q [], q [t "a"]]

/-- A submission of each of its two forms. -/
def submissions : List V :=
  [q [q [t "Order", t "ord-1"], t "ship", q [q [t "1", t "a"]], q [q [t "2", t "b"]]],
    q [t "Order", t "ord-1", t "ship", q [q [t "1", t "a"], q [t "2", t "b"]]]]

def frames : List V :=
  let narrow := q [q [t "detail", t "800"]]
  [q [q [q []], q [t "Order"], narrow, q [t "a"], q [], t ""],
    q [q [], q [q []], q [q [t "master", i 300], q [t "detail", i 800]], q [], q [], q []],
    q [q [], q [t "Order"], narrow, q [], q [], t "x", t "sales"],
    q [q [], q [q [t "submit", t "Order", t "ord-1", t "ship"]], narrow, q [], q [], t ""],
    q [q [], q [q [t "submit", t "Order", t "ord-1", t "ship"], q [t "1", t "a"]], narrow, q [], q [], t ""],
    q [q [], q [q [t "submit", q [t "Order", t "ord-1"], t "edit", q []], q [t "1", t "a"]], narrow, q [], q [], t "", t "b"]]

def steps : List V :=
  let entry := q [t "Order", q [t "Order", t "ord-1"], t "T"]
  let pane := q [t "master", t "sales"]
  [q [t "sales", q [q [pane, q [entry]], q [q [t "detail", t ""], q []]], t "open", t "a", t "b", entry, t "F", q [q [pane, entry]]],
    q [t "sales", q [], t "back", t "a", t "b", q [], t "T", q []]]

/-- What is accepted, and a body's type. -/
def headers : List V :=
  ["", "text/html", "TEXT/HTML ; q=0.5", "text/html;q=0", "text/html; q=0.000, application/json", "application/json",
    "application/json; charset=utf-8", " Application/JSON\t;x", "application/jsonp", "text/htmlx", "*/*",
    "application/json, text/html;q=0.1", ";", ",", "text/html;q=0.;a=b"].map t ++ [i 1]

def requests : List V :=
  let json := t "application/json"
  let post := fun (path : V) (body : V) => q [t "POST", path, json, body]
  let to := fun (name : String) => post (q [t name])
  [q [t "GET", q [], t "", q []], q [t "GET", q [t "Order", t "ord-1"], t "", q []], q [t "PUT", q [t "submit"], json, q []],
      to "other" (q []), post (t "submit") (q []), q [t "POST", q [t "submit"], t "text/plain", submissions.headD (t "")],
      q [t "GET"], t "GET"] ++
    submissions.map (to "submit") ++ frames.map (to "navigate") ++ steps.map (to "panes")

/-- What a verb may have answered, as its rows or as what it is. -/
def answers : List V :=
  (["200", "403", "404", "409", "422"].map fun s => q [q [t "status", t s], q [t "kind", t "item"],
    q [t "outcome", t "committed"], q [t "path", q [t "Order", t "ord-1"]], q [t "details", q [t "a"]]]) ++
  [q [q [t "status", t "200"]], q [q [t "kind", t "item"]], q [], q [t "refused", q []], t "a"]

def requested : List Case := List.flatten [
  (["verb:submit", "verb:create", "verb:replay", "verb:query", "submit", ""].map t ++ [i 1, q []]).map fun x =>
    ⟨"host:holds", t "host:holds", x⟩,
  (values ++ phrases ++ ["\t\r\n", " a ", "\u00A0"].map t).map fun x => ⟨"http:word", t "http:word", x⟩,
  (["1", "9", "10", "01", "0", "65535", "65536", "99999", "100000", "-1", "1.0", " 1", "٣", ""].map t ++ values ++ numbers).map
    fun x => ⟨"http:width", t "http:width", x⟩,
  headers.flatMap fun x => [⟨"http:json", t "http:json", x⟩, ⟨"http:wants", t "http:wants", x⟩],
  (cross (headers.take 6) (["200", "401", "403", "404", "409", ""].map t ++ [q []])).map fun x =>
    ⟨"http:paged", t "http:paged", x⟩,
  [("http:submission", submissions), ("http:frame", frames), ("http:panes", steps), ("http:linked", frames)].flatMap
    fun (f, vs) => (vs.flatMap fun v => v :: spoilt v).map fun x => ⟨f, t f, x⟩,
  requests.flatMap fun x => [⟨"http:asked", t "http:asked", x⟩],
  (cross answers (["status", "outcome", "details", "none", ""].map t)).map fun x => ⟨"http:said", t "http:said", x⟩,
  (requests.filterMap fun r => match ev (m := Except String) asking (fun _ => none) (pure ()) 100000 (t "http:asked") r with
      | .ok a => some a
      | .error _ => none).flatMap fun a => answers.flatMap fun x => ["text/html", "application/json"].map fun h =>
    ⟨"http:answered", t "http:answered", q [t "db", t "ann", t h, a, x]⟩]

/-- The tests of two texts that a rule asks (text:starts, text:ends, text:contains): of texts that begin or end alike, of
ones that hold the other in the middle, of the empty text, and of what are no two texts. -/
def compared : List Case :=
  let few := ["", "a", "ab", "ba", "aba", "abab", "b", "bab", "é", "aé", "éa", "😀", "a😀", "😀a", "\uFFFD"].map t
  ["text:starts", "text:ends", "text:contains"].flatMap fun f =>
    (cross few few ++ pairs).map fun x => ⟨f, t f, x⟩

/-- Decimals m / 10^s: 0, ones at and past a half, ones of fourteen digits and more, and ones so small or so finely scaled
that bringing them to another's scale would pass 64 bits. -/
def decimals : List V :=
  ([(0, 0), (1, 0), (-1, 0), (5, 1), (-25, 2), (3, 0), (-7, 0), (99999999999999, 0), (-99999999999999, 14), (100000000000005, 3),
    (123456789012345678, 9), (1, 25), (-3, 40), (999999999999999999, 0), (MAX, 20), (2, 1000)] : List (Int × Int)).map
    fun d => q [t "decimal", i d.1, i d.2]

/-- Numerals as a source may write one, and texts that are none. -/
def numerals : List V :=
  (["0", "-0", "+0", "007", "-7", "+7", "+-7", "--7", "7-", "+", "-", "", " 7", "7 ", "٣", "1.5", "-1.50", "+1.5", ".5", "5.",
    ".", "1.2.3", "1e3", "-1.5e-3", "1e", "e3", "1e+-5", "1E+05", "9223372036854775807", "9223372036854775808",
    "-9223372036854775808", "-9223372036854775809", "99999999999999999999", "0.00000000000000000000001",
    "12345678901234567890.5", "abc", "1a", "#", "922337203685477580", "9223372036854775799", "-922337203685477580.8", "1e18",
    "9e18", "9.3e18", "-9223372036854775808e0", "1e400", "1e-400", "1e5000", "1e-5000", "0e99999", "1e99999999999999999999",
    "1.00000000000000000000000000000000e1", "1e+", "1E5.5", "e", "1e5e5"]).map t

/-- Operands of a rule's calculations: numbers as texts, one as a number, and texts that are none. -/
def operands : List V :=
  (["0", "1", "-2.25", "1.5", "1e3", "+4", "0.000000001", "99999999999999", "-9223372036854775808", "", "x", "1a"].map t) ++ [i 7]

def reckoned : List Case := List.flatten [
  ["dec:add", "dec:sub", "dec:mul", "dec:div", "dec:ge"].flatMap fun f =>
    (cross decimals decimals ++ cross (decimals.take 3) [i 2, t "2", q []]).map fun x => ⟨f, t f, x⟩,
  decimals.flatMap fun d => [⟨"dec:sqrt", t "dec:sqrt", q [d]⟩, ⟨"dec:text", t "dec:text", d⟩],
  decimals.flatMap fun d => ([0, 2, 14, 20] : List Int).map fun k => ⟨"dec:round", t "dec:round", q [d, i k]⟩,
  decimals.flatMap fun d => ([0, 1, 2, 3, 7, 360] : List Int).map fun k => ⟨"dec:power", t "dec:power", q [d, i k]⟩,
  ["theta:aton", "json:scalar", "cn:atoi", "dec:parse", "read:kind_isint", "read:kind_isdec", "value:is_declex", "value:is_explex",
      "value:as_dec", "value:text", "value:isint", "value:root", "dec:abs"].flatMap fun f =>
    (numerals ++ numbers ++ [q [], q [t "1"]]).map fun x => ⟨f, t f, x⟩,
  ["value:plus", "value:minus", "value:times", "value:over", "value:rounded", "value:power"].flatMap fun f =>
    (cross operands operands).map fun x => ⟨f, t f, x⟩,
  ["read:firstn", "read:dropn"].flatMap fun f =>
    (cross (([0, 1, 2, 3, 4, 99] : List Int).map i) [q [], q [t "a"], q [t "a", i 1, q []]]).map fun x => ⟨f, t f, x⟩]

/-- Texts that write a date or an instant, and ones that come near to it: days that the calendar has or hasn't, each part left out,
fractions, offsets, and the ends of the years that four digits write. -/
def instants : List V :=
  (["1970-01-01", "1969-12-31", "2024-02-29", "2026-02-29", "1900-02-29", "2000-02-29", "2026-04-31", "2026-13-45", "2026-00-10", "2026-01-00",
    "2026/11/01", "2026-11-1", "0000-01-01", "0000-02-29", "9999-12-31", "2026-11-01T", "2026-11-01T10:00", "2026-11-01T10:00:00",
    "2026-11-01T10:00:00Z", "2026-11-01 10:00:00", "2026-11-01t10:00:00Z", "2026-11-01T10:00:00.5Z", "2026-11-01T10:00:00.", "2026-11-01T10:00:00.Z",
    "2026-11-01T10:00:00.123456789+05:30", "2026-11-01T10:00:00-05:30", "2026-11-01T10:00:00+0530", "2026-11-01T10:00:00+24:00",
    "2026-11-01T10:00:00*05:30", "2026-11-01T24:00:00Z", "2026-11-01T10:60:00Z", "2026-11-01T10:00:60Z", "2026-11-01T10:00:00ZZ", "2026-11-01Z",
    "0000-01-01T00:00:00Z", "9999-12-31T23:59:59Z", "0000-01-01T00:00:00+23:59", "1969-12-31T23:59:59Z", "\u0662026-11-01", "", "x"]).map t

/-- Numbers of units: whole, broken, below zero, ones that lead past the years, and ones that are no number. -/
def durations : List V :=
  (["0", "1", "-1", "0.5", "-0.5", "1.0000058", "1e3", "-1e300", "1000000000000", "1000000000001", "999999999999999999", "x", ""].map t) ++ [i 30, i (-31), q []]

def dated : List Case := List.flatten [
  ["time:is", "time:secs"].flatMap fun f => (instants ++ [i 2026, q []]).map fun x => ⟨f, t f, x⟩,
  instants.flatMap fun x => durations.flatMap fun d => ([86400, 1] : List Int).map fun k => ⟨"time:shift", t "time:shift", q [x, d, i k]⟩,
  ([0, -1, 86399, 86400, -86401, 951782400, -62167219200, 253402300799] : List Int).map fun s => ⟨"tpl:iso_fmt", t "tpl:iso_fmt", i s⟩,
  ([0, -1, -62167219201, 253402300800, MIN, MAX] : List Int).map fun s => ⟨"time:written", t "time:written", i s⟩,
  ([0, -1, 59, 60, -719528, 2932896, 11016] : List Int).map fun x => ⟨"tpl:civil", t "tpl:civil", i x⟩]

/-- Characters on both sides of the ends of the alphabets and the digits, the ones that JSON and HTML write otherwise, and what is no character. -/
def characters : List V :=
  (["A", "Z", "a", "z", "@", "[", "`", "{", "é", "É", "ß", "0", "9", "/", ":", "_", "-", " ", "\"", "\\", "\n", "\r", "\t", "\x00", "\x01", "\x08",
    "\x0B", "\x0C", "\x1F", "\x7F", "<", ">", "&", "'", "😀", "", "ab"] : List String).map t ++ [i 1, q []]

def lettered : List Case := List.flatten [
  ["chardown", "charup", "charisup", "charislow", "slug:alnum", "escape_html:esc", "quote_str:esc"].flatMap fun f =>
    characters.map fun x => ⟨f, t f, x⟩,
  ["strdown", "slug", "escape_html", "quote_str"].flatMap fun f =>
    (phrases ++ texts ++ characters ++ (["__a__b__", "Ünder 1", "A-b_C d", "___"] : List String).map t).map fun x => ⟨f, t f, x⟩,
  (cross ((["", "a", "ab", "abc", "éa"] : List String).map t) ((["", "a", "ab", "b", "abcd", "é"] : List String).map t) ++ pairs).map fun x => ⟨"strip_prefix", t "strip_prefix", x⟩,
  pairs.map fun x => ⟨"or", t "or", x⟩,
  ["rotl", "rotr", "theta:last", "theta:butlast"].flatMap fun f => values.map fun x => ⟨f, t f, x⟩,
  (cross [q [], q [t "a"], q [t "a", i 2, q []], t "a"] ([-1, 0, 1, 2, 3].map i)).map fun x => ⟨"theta:nth", t "theta:nth", x⟩]

/-- Texts as a letter has them: greetings, signatures, titles, lists, dashes and marks, and ones that come near to them. -/
def letters : List V :=
  (["Hi Ann,", "hi ann", "Hello", "Hello,\nthe plan is new.", "Hey there!", "Dear Bob,\n\nThanks.", "History is long.", "The plan is new.", "Best,\nBob", "Best, Bob",
    "Thanks,\nBob\n", "Thanks for the note.", "Regards", "a\n\nSincerely,\nAnn Lee", "a - b", "a -- b", "a\u2014b", "a\u2013b", "well-known", "- a\n- b", "* a", "1. a\n2. b", "# Title",
    "a # b", "**bold**", "a * b", "`code`", "[a](b)", "| a | b |", "> said", "The Plan Is New", "The plan", "The Plan:", "PLAN", "Plan\nIt is new.", "one", "", " ", "\n", "\n\n a \n",
    "http://a.b/c_d_e"] : List String).map t

def styled : List Case :=
  (["text:dashed", "text:marked", "text:greeted", "text:signed", "text:titled", "text:lines", "text:words", "text:ascii"].flatMap fun f =>
    (letters ++ texts ++ [i 1, q []]).map fun x => ⟨f, t f, x⟩)

/-- Sentences that say facts or ask for them, whole and broken: a quote in a value, none around one, two values with nothing between them, spaces more than one, `what` in the words and in a value, and a hyphen that binds. -/
def sentences : List V :=
  (["Plan 'Starter' costs Monthly Price '29'.", "Plan 'O''Brien''s' includes  Feature 'a '' b' . ", "Plan 'Starter' is open.", "Plan is open.", "'x' is", "Plan 'x costs", "Plan 'a''b'",
    "Plan '' is open.", "Plan 'a.' costs '.'", "Plan ''''", "'", "''", "'''", "a 'b' c 'd' e 'f'", "", "Plan 'Starter' costs what Monthly Price?", "What Plan costs Monthly Price '29'?",
    "what Plan costs what Monthly Price", "Plan 'what' costs what?", "what", "Plan 'x costs what Monthly Price?",
    "Plan 'x' has monthly- Call Limit '5'.", "Plan has monthly - Call Limit", "first-"] : List String).map t

def sentenced : List Case :=
  (["said:read", "said:spaced", "said:bare", "said:unasked", "said:wording", "said:marks", "said:count"].flatMap fun f => (sentences ++ letters ++ texts ++ [i 1, q []]).map fun x => ⟨f, t f, x⟩) ++
  (["said:at", "said:value", "said:open"].flatMap fun f => sentences.flatMap fun x => [t "1", t "2", t "3", t "0", t "01", t "x", i 1].map fun k => ⟨f, t f, q [k, x]⟩) ++
  (sentences.flatMap fun x => sentences.map fun y => ⟨"said:answers", t "said:answers", q [x, y]⟩)

/-- URLs that write a host: an address in each of the ways that a browser reads, with what stands around it, and what comes near to one. -/
def urls : List V :=
  (["http://127.0.0.1/x", "HTTPS://u:p@127.1:8080?q=@evil.example", "http://2130706433#/@evil.example", "http:0x7f.1", "http:\\\\017700000001\\@evil.example/", "\thttp:///0177.0.0.01/a b ",
    "http://127.0.0.1./", "http://127.0.0.1../", "1.2.3.4.5", "http://256.1.1.1", "http://1.2.3.256", "http://1.2.65535", "http://1.2.65536", "4294967295", "4294967296", "0x", "08.1.1.1",
    "1..2", "http://%31%32%37.0.0.1/", "http://%2531.0.0.1/", "http://\uFF11\uFF12\uFF17.0.0.1/", "http://[::1]:80/", "::1", "http://[::ffff:10.0.0.1]/", "::ffff:a00:1", "[fe80::1%25eth0]",
    "fe80::1%eth0", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7::", "1:2:3:4:5:6:7:8:9", "1::2::3", ":1:", ":::", "::1.2.3", "::01.2.3.4", "12345::", "g::", "http://localhost:3000", "LOCALHOST.",
    "http://localhost.evil.example", "http://evil.example/127.0.0.1", "http://a@b@127.0.0.1", "ws://10.1.2.3", "ftp:10.1.2.3", "http", "https:", "//10.1.2.3/a", "http://", "", " ", "http://a:b:c/"] :
      List String).map t

def blocks : List V :=
  (["127.0.0.0/8", "10.0.0.0/8", "10.0.0.0/33", "0.0.0.0/0", "1.2.3.4", "::1/128", "::1", "fe80::/10", "fc00::/7", "::/0", "::ffff:0:0/96", "10.0.0.0/", "10.0.0.0/8/8", "10.0.0/8", "x/8", ""] :
      List String).map t

def addressed : List Case := List.flatten [
  urls.flatMap fun x => [⟨"net:said", t "net:said", x⟩, ⟨"net:host", t "net:host", x⟩],
  blocks.map fun x => ⟨"net:block", t "net:block", x⟩,
  (cross (urls ++ [i 1, q []]) ([t "127.0.0.0/8", i 8]) ++ cross ((["10.1.2.3", "::1", "http://[fe80::1%25eth0]/", "a.example"] : List String).map t) blocks).map fun x =>
    ⟨"net:in_block", t "net:in_block", x⟩]

/-- JSON texts, ones with blanks, escapes and numbers of every form, and ones that are cut off or are none. -/
def jsons : List Case :=
  (["{}", "[]", " [ ] ", "{\"a\":1}", "{ \"a\" : [1, \"b\", {\"c\": null}] , \"d\" : \"\" }", "[[],[[]],{}]", "\"a\\nb\\t\\\"\\\\\\/\\b\\f\\r\"", "\"\\u0041\\u000a\\u00e9\\uD83D\\uDE00\"",
    "\"\\u004\"", "\"é😀\"", "1", "-1", "0", "1.5", "1e3", "-0", "9223372036854775807", "9223372036854775808", "true", "false", "null", "[true,false]", "[1,2", "{\"a\"", "\"a", "{\"a\":}", "[1 2]",
    "[1,]", "", " ", "a", "{a:1}", "[\"a\"]x", "\n{\n\"a\"\n:\n1\n}\n"] : List String).map fun s => ⟨"json:read", t "json:read", t s⟩

/-- Example facts of a design's fact types, as the procedure takes them. -/
def designs : List V :=
  let fact := fun (name : String) (players : List String) (keys must : List V) (rows : List (List String)) =>
    q [t name, q (players.map t), q keys, q must, q (rows.map fun r => q (r.map t))]
  let score := fact "score" ["Student", "Mark", "Subject"] [] [] [["ann", "5", "cs"], ["ann", "6", "ma"], ["bob", "5", "cs"], ["bob", "6", "cs2"], ["cat", "5", "ma"]]
  let drives := fact "drives" ["Person", "Car"] [q [i 2]] [] [["ann", "c1"], ["ann", "c2"], ["bob", "c3"]]
  let speaks := fact "speaks" ["Person", "Language"] [q [i 1, i 2]] [i 1] [["ann", "en"], ["ann", "fr"], ["bob", "en"]]
  let born := fact "born" ["Person", "Year", "Place"] [q [i 1]] [] [["ann", "1990", "oslo"], ["bob", "1990", "rome"]]
  let types := q ([("Student", ["ann", "bob", "cat"]), ("Person", ["ann", "bob"]), ("Mark", ["5", "6", "7"]), ("Subject", ["cs", "ma", "cs2"]), ("Car", ["c1", "c2", "c3"]),
    ("Language", ["en", "fr"]), ("Year", ["1990"]), ("Place", ["oslo", "rome", "bonn"]), ("Ghost", [])].map fun (n, p) => q [t n, q (p.map t)])
  [q [q [score, drives, speaks], types], q [q [born], types], q [q [fact "none" ["Person"] [] [] []], types], q [q [], q []], q [q [score], q []]]

def designed : List Case :=
  ["csdp:s2", "csdp:s4", "csdp:s5", "csdp:s7"].flatMap (fun f => designs.map fun x => ⟨f, t f, x⟩) ++
    designs.map fun x => ⟨"csdp:subtype_candidates", q [t "COMP", t "csdp:subtype_candidates", i 2], x⟩

/-- The pairs that a definition of lambda/base holds as its constant. -/
def constants : V → List (V × V)
  | .q #[.s "CONST", .q ps] => ps.toList.filterMap fun | .q #[a, b] => some (a, b) | _ => none
  | _ => []

def stepped (f : V) : Option V := (ev (m := Except String) asking (fun _ => none) (pure ()) 100000 (t "rewrite:step") f).toOption

-- what lambda/base says that one step makes of each of its forms is what one makes, and where a function answers, the one it becomes answers the same
#guard (constants L.«rewrite:witness_pins»).length == 5 && (constants L.«rewrite:witness_pins»).all fun (f, g) => stepped f == some g
#guard (constants L.«rewrite:witness_apply»).length == 4 && (constants L.«rewrite:witness_apply»).all fun (f, x) =>
  let at_ := fun g => (ev (m := Except String) asking (fun _ => none) (pure ()) 100000 g x).toOption
  (at_ f).isSome && (stepped f).bind at_ == at_ f

def rewritten : List Case :=
  (constants L.«rewrite:witness_pins» ++ constants L.«rewrite:witness_apply»).flatMap fun (f, _) =>
    [⟨"rewrite:step", t "rewrite:step", f⟩, ⟨"rewrite:normalize", t "rewrite:normalize", f⟩]

/-- A program's answer over the store, by what it does: a table made anew, then the steps asked. -/
def over (f : String) (args : V) : V :=
  q [t "COMP", t f, q [t "CONS", i 1, q [t "CONST", args]]]

/-- The operands spread after the database: <database, a1, ..., an>. -/
def spread (f : String) (args : List V) : V :=
  q (([t "COMP", t f, q (t "CONS" :: i 1 :: args.map fun a => q [t "CONST", a])] : List V))

def step (kind sql : String) (ps : List V := []) (guard : Option String := none) : V :=
  q ([t kind, t sql, q ps] ++ (guard.map t).toList)

/-- What the database engine answers: the body of a verb, at <database, caller, arguments>, with the answer the
function's row declares, in the order they are asked. -/
def engine : List (String × V × Option V) :=
  let make := [step "exec" "drop table if exists t", step "exec" "create table t (a text, b)"]
  let program (steps : List V) := over "sqlite:program" (q (make ++ steps))
  let ok (xs : List V) : Option V := some (q [t "committed", q (([i 0, i 0] : List V) ++ xs)])
  let read (sql : String) (ps : List V := []) := spread "sqlite:query" [t sql, q ps]
  let row (xs : List String) : V := q (xs.map t)
  [ -- rows: each value the text SQLite gives it, NULL as #
    ("sqlite:query", read "select 1, -2, 1.5, 'x', null, '' where 1", some (q [row ["1", "-2", "1.5", "x", "#", ""]])),
    -- a real as SQLite prints one with fifteen digits
    ("sqlite:query", read "select 0.0001, 0.00001, -0.0000234, 1.5e-7, 0.1 + 0.2, 1.0 / 3, 1e14, 1e15, 2.0",
      some (q [row ["0.0001", "1.0e-05", "-2.34e-05", "1.5e-07", "0.3", "0.333333333333333", "100000000000000.0", "1.0e+15",
        "2.0"]])),
    ("sqlite:query", read "select 1 where 0", some (q [])),
    ("sqlite:query", read "select ?1, ?2, typeof(?1), typeof(?2)" [i 5, t "5"], some (q [row ["5", "5", "integer",
      "text"]])),
    ("sqlite:query", read "select ?1 is null, ?1" [t "#"], some (q [row ["0", "#"]])),
    ("sqlite:query", read "select ?1, length(?1)" [t "é😀"], some (q [row ["é😀", "2"]])),
    ("sqlite:query", read "select nonsense", none), ("sqlite:query", read "select ?1" [q []], none),
    ("sqlite:query", spread "sqlite:query" [t "select 1"], none), ("sqlite:query", spread "sqlite:query" [i 1, q []],
      none),
    -- a program is its steps in order in one transaction: exec answers the rows changed, rows its rows, # bound as NULL
    ("sqlite:program", program [step "exec" "insert into t values (?1, ?2)" [t "x", i 1],
      step "rows" "select * from t"],
      ok [i 1, q [row ["x", "1"]]]),
    ("sqlite:query", read "select * from t", some (q [row ["x", "1"]])),
    ("sqlite:program", program [step "exec" "insert into t values (?1, ?2)" [t "#", t "#"],
      step "rows" "select a is null, b is null from t", step "rows" "select ?1 is null" [t "#"]],
      ok [i 1, q [row ["1", "1"]], q [row ["1"]]]),
    -- put binds a text # as itself
    ("sqlite:program", program [step "put" "insert into t values (?1, ?2)" [t "#", t "y"],
      step "rows" "select a is null, a from t"],
      ok [i 1, q [row ["0", "#"]]]),
    -- exec of a statement that changes no row, and of one that changes several
    ("sqlite:program", program [step "exec" "insert into t values ('a', 1), ('b', 2), ('c', 3)",
      step "exec" "delete from t where b > 5",
      step "exec" "delete from t where b > 1"], ok [i 3, i 0, i 2]),
    -- fix runs its statement until it changes nothing and answers the rows changed in all
    ("sqlite:program", program [step "exec" "insert into t values ('a', 1)",
      step "fix" "insert into t select a, b + 1 from t where b < 4 and b + 1 not in (select b from t)",
        step "rows" "select count(*) from t"],
      ok [i 1, i 3, q [row ["4"]]]),
    -- a guard is a select, and its step is asked only where it answers a row
    ("sqlite:program", program [step "exec" "insert into t values ('a', 1)" [] (some "select 1 from t"),
      step "exec" "insert into t values ('a', 1)" [] (some "select 1 where not exists (select 1 from t)"),
      step "rows" "select 7" [] (some "select 1 from t")], ok [q [], i 1, q [row ["7"]]]),
    -- an empty guard guards nothing, and what a step says after its guard, the fact type that it changes, is for whoever
    -- watches the store
    ("sqlite:program", program [q [t "put", t "insert into t values (?1, ?2)", q [t "w", t "z"], t "", t "AHasB"],
      step "rows" "select a, b from t"], ok [i 1, q [row ["w", "z"]]]),
    -- refuse answers no row or stops the program, which answers its step and its rows and leaves the store as it was
    ("sqlite:program", program [step "exec" "insert into t values ('kept', 1)"], ok [i 1]),
    ("sqlite:program", program [step "refuse" "select * from t", step "exec" "insert into t values ('lost', 1)",
      step "refuse" "select a from t", step "exec" "nonsense"], some (q [t "refused", i 5, q [row ["lost"]]])),
    ("sqlite:query", read "select a from t", some (q [row ["kept"]])),
    -- deny answers its rows, and any row makes the program's answer each step denied, with nothing kept
    ("sqlite:program", program [step "deny" "select 1 where 0", step "deny" "select 'p'",
      step "exec" "insert into t values ('lost', 1)",
      step "deny" "select a, b from t"], some (q [t "denied", q [q [i 4, q [row ["p"]]], q [i 6, q [row ["lost",
        "1"]]]]])),
    ("sqlite:query", read "select a from t", some (q [row ["kept"]])),
    -- a step that fails is ⊥ and keeps nothing
    ("sqlite:program", program [step "exec" "insert into t values ('lost', 1)", step "exec" "nonsense"], none),
    ("sqlite:query", read "select a from t", some (q [row ["kept"]])),
    ("sqlite:program", program [step "none" "select 1"], none), ("sqlite:program", program [t "exec"], none),
    ("sqlite:program", over "sqlite:program" (q []), some (q [t "committed", q []])),
    ("sqlite:program", over "sqlite:program" (t "a"), none),
    ("sqlite:program", program [q [t "exec", t "insert into t values ('two', 2)"]], ok [i 1]),
    -- run: one statement for each row, the count of rows run
    ("sqlite:run", spread "sqlite:run" [t "insert into t values (?1, ?2)", q [q [t "r", i 1], q [t "#", t "s"]]],
      some (i 2)),
    ("sqlite:query", read "select a is null, b, typeof(b) from t where b <> 2 or a is null",
      some (q [row ["0", "1", "integer"], row ["1", "s", "text"]])),
    ("sqlite:run", spread "sqlite:run" [t "insert into t values (?1, ?2)", q []], some (i 0)),
    ("sqlite:run", spread "sqlite:run" [t "nonsense", q [q []]], none),
    -- what needs a text or a pair of them is ⊥ at anything else
    ("sqlite:exec", spread "sqlite:exec" [i 1], none), ("sqlite:exec", spread "sqlite:exec" [t "nonsense"], none),
    ("sqlite:data_version", q [t "COMP", t "sqlite:data_version", q [t "CONST", i 1]], none),
    -- a scratch database is its own: a script, then a query
    ("sqlite:scratch", q [t "COMP", t "sqlite:scratch", q [t "CONST",
      q [t "create table u (a); insert into u values (1), (2)",
      t "select sum(a), ?1 from u", q [t "#"]]]], some (q [row ["3", "#"]])),
    ("sqlite:scratch", q [t "COMP", t "sqlite:scratch", q [t "CONST", q [t "", t "select a from t", q []]]], none),
    -- the platform's own words, whose answers are the platform's: ⊥ where the operand is not one they take
    ("crypt:encrypt", q [t "COMP", t "crypt:decrypt", q [t "CONS", q [t "CONST", t "key"], q [t "COMP",
      t "crypt:encrypt", q [t "CONST",
      q [t "key", t "é😀"]]]]], some (t "é😀")),
    ("crypt:decrypt", q [t "COMP", t "crypt:decrypt", q [t "CONS", q [t "CONST", t "other"], q [t "COMP",
      t "crypt:encrypt", q [t "CONST",
      q [t "key", t "x"]]]]], none),
    ("crypt:decrypt", q [t "COMP", t "crypt:decrypt", q [t "CONST", q [t "key", t "nonsense"]]], none),
    ("crypt:encrypt", q [t "COMP", t "crypt:encrypt", q [t "CONST", q [t "key"]]], none),
    ("crypt:encrypt", q [t "COMP", t "crypt:encrypt", q [t "CONST", q [t "key", q []]]], none),
    ("crypt:encrypt", q [t "COMP", t "crypt:decrypt", q [t "CONS", q [t "CONST", t "key"], q [t "COMP",
      t "crypt:encrypt", q [t "CONST", q [t "key", i 1]]]]], some (t "1")),
    ("crypt:verify", q [t "COMP", t "crypt:verify", q [t "CONST", q [t "RS256", t "k"]]], none),
    -- a request that is none is answered as one that reached nobody: status 0 and the host's own words
    ("fetch", q [t "COMP", i 1, t "fetch", q [t "CONST", i 1]], some (t "0"))]

/-! ## The suite -/

/-- The definitions the cases name, over those of lambda/base: a definition's own name, one another calls, one no
application of which has a value, one that answers its whole operand, one that makes the function that pairs its object
with an operand, an object that it makes this of and one that nothing is made of. -/
def defs : List (String × V) := [
  ("case:swap", q [t "CONS", i 2, i 1]), ("case:twice", q [t "COMP", t "case:swap", t "case:swap"]),
  ("case:both", q [t "CONS", i 1, i 1]), ("case:fails", q [t "COMP", i 1, q [t "CONST", q []]]), ("case:whole", t "id"),
  ("case:maker", q [t "CONS", q [t "CONST", t "CONS"], q [t "CONS", q [t "CONST", t "CONST"], t "id"], q [t "CONST", t "id"]]),
  ("case:made", q [t "MADE", t "case:maker", q [t "k", i 1]]), ("case:unmade", q [t "MADE", t "case:fails", t "k"])]

def table : Defs := defs.foldl (fun d p => d.insert p.1 p.2) asking

partial def json : V → String
  | .s s => (Lean.Json.str s).compress
  | .n n => toString n
  | .q xs => "[" ++ ",".intercalate (xs.toList.map json) ++ "]"

/-- The answer at f:x: none where the mu is ⊥; and no case may be one the mu does not end on. -/
def answer (c : Case) : Except String (Option V) :=
  match ev (m := Except String) table reg (pure ()) 100000 c.f c.x with
  | .ok v => .ok (some v)
  | .error e => if (e.splitOn "out of fuel").length > 1 then .error s!"no end: {showV c.f} : {showV c.x}" else .ok none

/-- The answers to all of them, a hundred to a task. -/
partial def answersOf (cs : List Case) : List (Case × Task (Except String (Option V))) :=
  if cs.isEmpty then [] else
    let part := cs.take 100
    let all := Task.spawn fun _ => (part.map answer).toArray
    (part.zipIdx.map fun (c, k) => (c, all.map fun a => a.getD k (.ok none))) ++ answersOf (cs.drop 100)

def main : IO Unit := do
  let some dir ← IO.getEnv "AREST_CONFORMANCE" | IO.println "AREST_CONFORMANCE names no directory"
  let mut lam := Text.line "route:unanswered"
    (q [t "COMP", t "implode", q [t "CONS", q [t "CONST", t ": "], t "id"]])
  for (n, b) in defs do lam := lam ++ Text.line n b
  let mut rows : Array String := #[]
  let mut asked : List (String × V × String × Option V) := []
  for (c, a) in answersOf (cases ++ registered ++ requested ++ compared ++ reckoned ++ dated ++ lettered ++ styled ++ sentenced ++ addressed ++
      jsons ++ designed ++ rewritten) do
    asked := (c.rule, q [t "COMP", t "apply", q [t "CONST", q [c.f, c.x]]], s!"{showV c.f} : {showV c.x}",
      ← IO.ofExcept a.get) :: asked
  for (rule, body, out) in engine do asked := (rule, body, showV body, out) :: asked
  for (rule, body, said, out) in asked.reverse do
    lam := lam ++ Text.line s!"verb:case_{rows.size}" body
    rows := rows.push ("[" ++ ",".intercalate [json (.s rule), json (.s said), match out with
      | some v => "[" ++ json v ++ "]"
      | none => "[]"] ++ "]")
  IO.FS.writeFile (dir ++ "/app.lam") lam
  IO.FS.writeFile (dir ++ "/cases.json") ("[" ++ ",\n".intercalate rows.toList ++ "]\n")
  let bottoms := (asked.filter (·.2.2.2.isNone)).length
  IO.println s!"{asked.length} applications, {bottoms} of them ⊥, written to {dir}"

end Conformance

#eval Conformance.main
