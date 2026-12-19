/-
readings-census: how much of a corpus of readings the proved parser (Verbalization.parse over the vocabulary
segmentation) reads, and how much of what it reads the core compiles (Core.schemaOf, and Core.Join for bound rules).
Each sentence of each markdown file is lexed into the parser's tokens, the vocabulary is every noun the corpus declares
(an entity type, a value type, a subtype, the object type an objectification makes, and the value type a general
reference mode names, `Order(.Order Id)` naming Order Id), and each sentence is parsed. A sentence the parser refuses is
counted by its shape: what it opens with, and whether it holds a quoted literal (a fact about an instance), a "that" or
a "some" (a role path the parser's rules do not bind), or an "iff". The lexer is not proved: it is the boundary between
a file's text and Proposition 1's tokens. It splits a hyphen that ends a word off it ("lower-" is "lower" and "-"), as
those tokens say the hyphen that binds an adjective to the noun after it; a word of hyphens alone stays whole. An
objectification says its reading between double quotes: "objectifies" before a word the opening quote starts is one
keyword with that quote, and the quote that ends the reading's last word another (Kw.objectifies, Kw.endQuote). A
keyword phrase's first word is matched without case, as a sentence may open with it, and its other words as written, so
a capitalized noun is no word of one: `that Object Type is an Entity Type` says the noun Entity Type. A modality's
phrase leaves the sentence at its start, so the constraint after it opens as it would alone: the "each" of
`It is obligatory that each Memory has some Kind` is the keyword, as the "If some" of a subset is. A modality said after
a For-list, where Halpin's verbalization appends it, is read before the For-list, where NORMA's verbalizer writes it for
the same constraint (modalFirst). A role's binder "more than one" or "the same" is a keyword where a noun follows it,
its word capitalized or an adjective bound to it, as Halpin and Curland's verbalization says it; before another word it
is predicate text (`VIN allows more than one year`). "No" opening a sentence is the keyword, as "Each" is: a noun that
opens with it is said quoted; and "no" opening a rule's antecedent, after its "if", its "iff" or its "and", is the
keyword where a noun follows it (Q.no), and before another word predicate text. A clause of a rule, an aggregate or a
prohibition, of a For-each sentence, a disjunctive mandatory or a choice, that says a declared reading's bound
adjectives bare, a reading no fact type declares, reads that declared reading, its roles in the same order
(bindClauses): `App has navigable Domain` reads `App has navigable- Domain`.

  lake exe readings-census <dir or file>...
  CENSUS_DUMP=<shape> ...         also prints each refused sentence of that shape, as a DUMP line
  CENSUS_DUMP=all ...             also prints every refused sentence
  CENSUS_DUMP=foreach ...         also prints each For-each sentence whose reading names no fact type and that says
                                  no external uniqueness, as a FOREACH line
  CENSUS_DUMP=mcs ...             also prints each mandatory: its place among the constraints, its fact type and role,
                                  and how many roles it counts, as an MC line
  CENSUS_DUMP=xucs ...            also prints each external uniqueness: its join's name and the fact type of each leg,
                                  as an XUC line
  CENSUS_DUMP=joins ...           also prints each bound rule that does not compile to a join, with the readings in it
                                  no fact type declares, as a JOIN line
  CENSUS_DUMP=lambda ...          also prints each compiled rule's emitted form (Core.JoinForm.compileJR) as lambda
  CENSUS_DUMP=heads ...           also prints each bound rule's consequent reading, after whether it is declared derived only
  CENSUS_DUMP=unfixed ...         also prints each join rule left out for denying a fact type a sentence declares
                                  derived that the rules derive short of what the sentences say (Core.shortOf), or,
                                  where the rules kept would not be stratified, any fact type a sentence declares
                                  derived: its consequent's fact type, then each such denied fact type with the rules
                                  that derive it, each as its said and denied legs' count ("declared" where no rule
                                  derives it), as an UNFIXED line
  CENSUS_DUMP=values ...          also prints each noun whose value sentences list different values, as a VALUES line
  CENSUS_DUMP=rings ...           also prints each ring sentence's kind, how many tests it compiles to, and its
                                  reading, as a RING line
  CENSUS_DUMP=quantified ...      also prints each quantified sentence in a reading no fact type declares, as a QUANT
                                  line
  CENSUS_DUMP=rmap ...            also prints each declared fact type's table under Halpin's default grouping
                                  (Core.halpinGrouping): its name, the table and its nouns, as an RMAP line
  CENSUS_DUMP=keys ...            also prints each uniqueness over a fact type of three roles or more: its fact type,
                                  the positions it spans and the fact type's nouns, as a KEY line
  CENSUS_DUMP=disj ...            also prints each disjunctive mandatory read and the fact types of its clauses'
                                  roles, as a DISJ line
  CENSUS_DUMP=compound ...        also prints each compound reference scheme, its parts and the sentences it
                                  abbreviates, or "ambiguous" where a part has more than one declared reading
  CENSUS_DUMP=unread ...          also prints each fact a sentence says that is not read into a declared fact type
                                  (Core.unreadOf), its reading's nouns and its values, as an UNREAD line
  CENSUS_DUMP=impossible ...      also prints each sentence of facts said together under "It is impossible that" or
                                  "It is forbidden that" that compiles to no test, with why, as an IMPOSSIBLE line
  CENSUS_DUMP=restricted ...      also prints each restricted constraint read, with the reading of each of its atoms, as
                                  a DUMP line
  CENSUS_DUMP=relative ...        also prints each rule, or facts said together, read with each relative clause a fact
                                  of its own (Verbalization.relative), with the reading of each of its atoms, as a DUMP
                                  line
  CENSUS_EMIT=<file> ...          also writes the schema's create, closing (Core.createWV), as the DEF app:create, and
                                  the DEF test:app_create_empty, which holds a host to Core.createWSpec over the empty
                                  population and input; the judged create from what a write adds over a closed store's
                                  table (Core.createTV), which answers the facts a write adds where it adds no violation
                                  and names those a refused one adds, as app:create_local, the closing of loaded facts
                                  no write has closed (Core.closeStrataV) as app:close, and the fact types a write loads
                                  (Core.readsF) as app:reads; the judged write from what it adds with the checks that
                                  say it is exact (Core.placedJV), as app:judge, and the model of the schema's rules
                                  and aggregates (Core.closeStrataAV over Core.strataA) as app:model, which a served
                                  store's table is built by; each constraint's name in refusal order as app:cnames;
                                  with test:app_create_local, test:app_close, test:app_reads, test:app_judge and
                                  test:app_model holding a host to Core.createTSpec, Core.stratSpec, Core.rdU,
                                  Core.placedJSpec and Core.modelSpec over an input of one fact of the first rule's
                                  first said leg, app:create_local's and app:judge's over a table of the fact types its
                                  write loads, each empty; and prints how many fact types each fact type's write loads,
                                  and how many rules say no leg (LocalWrite asks for none)
  CENSUS_SHARE=<n> ...            with CENSUS_EMIT, writes each form the DEFs repeat of at least n values once, as a
                                  DEF of its own called by name where it recurs (Core.Share), 48 where it is unset;
                                  0 writes each DEF whole
  CENSUS_TIME=1 ...               also prints, to stderr, the time taken to parse and to compile the schema, the
                                  time at which each part of the report is printed, and with CENSUS_EMIT the time at
                                  which each DEF's text is written

The schema is computed by Core.schemaOfFast, proved the same as Core.schemaOf. The relational map is Halpin's default
grouping, Core.halpinIn over the schema's uniqueness and mandatory constraints, with each fact type listed once and the
top of a noun's chain of absorbing subtype pairs (Core.topIn over Core.absorbPairs) computed once for each subtype.
-/
import LambdaHost.Core.Readings
import LambdaHost.Core.Emit
import LambdaHost.Core.Rmap
import LambdaHost.Core.Local
import LambdaHost.Core.Judge
import LambdaHost.Core.Csdp
import LambdaHost.Core.Exact
import LambdaHost.Core.Share
import LambdaHost.Core.Sql
import LambdaHost.Core.Ask
import LambdaHost.Core.Serve
import LambdaHost.Core.Fed
open Verbalization

instance : Hashable Verbalization.BReading := ⟨fun r => hash (r.head, r.mids, r.tail)⟩

namespace Census

inductive Raw where
  | w (s : String)
  | p (c : Char)
  | lit (s : String)
  | ref (s : String)
deriving Inhabited

def punct : List Char := [',', ';', ':', '{', '}']

/-- A quoted literal's text and what follows it: it closes at a quote that ends a word (followed by a space, a
punctuation mark, a period or nothing), so an apostrophe inside it stays; two quotes inside it are one apostrophe
(`'Maslow''s hierarchy'`). -/
def litEnd (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '\'' :: '\'' :: d :: rest =>
    if d.isWhitespace || punct.contains d || d == '.' || d == ')' then (('\'' :: acc).reverse, d :: rest)
    else litEnd ('\'' :: acc) (d :: rest)
  | '\'' :: rest =>
    match rest with
    | [] => (acc.reverse, [])
    | d :: _ => if d.isWhitespace || punct.contains d || d == '.' || d == ')' then (acc.reverse, rest)
      else litEnd ('\'' :: acc) rest
  | c :: rest => litEnd (c :: acc) rest

/-- A word's rest after the character prev, and what follows it: it ends at a space, an opening parenthesis, a quote or
a punctuation mark, save a colon or an apostrophe between two letters, which stays in the word, as lambda's names keep a
colon (`schema:Thing`) and a possessive its apostrophe (`a Customer's Order`). -/
def wordEnd (prev : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | d :: rest =>
    let inner := (d == ':' || d == '\'') && prev.isAlpha && match rest with | e :: _ => e.isAlpha | [] => false
    if d.isWhitespace || d == '(' || ((d == '\'' || punct.contains d) && !inner) then ([], d :: rest)
    else let (v, r) := wordEnd d rest; (d :: v, r)

partial def rawLex : List Char → List Raw
  | [] => []
  | c :: cs =>
    if c.isWhitespace then rawLex cs
    else if c == '\'' then
      let (v, rest) := litEnd [] cs
      .lit (String.ofList v) :: rawLex rest
    else if c == '(' && cs.head? == some '.' then
      let (v, rest) := cs.tail.span (· != ')')
      .ref (String.ofList v) :: rawLex (rest.drop 1)
    else if punct.contains c then .p c :: rawLex cs
    else
      let (v, rest) := wordEnd c cs
      let w := c :: v
      if w.getLast? == some '-' && w.any (· != '-') then
        .w (String.ofList w.dropLast) :: .w "-" :: rawLex rest
      else .w (String.ofList w) :: rawLex rest

def low (s : String) : String := s.toLower

def trimS (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Whether the raw items open with these words, each said as it is. -/
def saysWords : List String → List Raw → Option (List Raw)
  | [], rest => some rest
  | p :: ps, .w s :: rest => if s == p then saysWords ps rest else none
  | _, _ => none

/-- Whether the raw items open with a keyword phrase: its first word compared without case, as a sentence may open
with it, and the rest as they are, so a capitalized noun is no word of one (`that Object Type is an Entity Type` says
the noun Entity Type, not the declaration's "is an entity type"). -/
def opensWith : List String → List Raw → Option (List Raw)
  | [], rest => some rest
  | p :: ps, .w s :: rest => if low s == p then saysWords ps rest else none
  | _, _ => none

/-- Whether a noun comes next, after a role's binder: a capitalized word, or an adjective bound to the noun after it by
its hyphen ("more than one measured- Churn Category"). -/
def capNext : List Raw → Bool
  | .w _ :: .w "-" :: _ => true
  | .w s :: _ => (s.toList.head?.map Char.isUpper).getD false
  | _ => false

/-- Whether a phrase is a keyword where it is said: a role's binder only before a noun. -/
def phraseOK (k : Kw) (r : List Raw) : Bool :=
  match k with
  | .moreThanOne | .theSame => capNext r
  | _ => true

def num? : Raw → Option Nat
  | .w s => s.toNat?
  | _ => none

def phrases : List (List String × Kw) :=
  [ (["it", "is", "obligatory", "that"], .deon .obligatory),
    (["it", "is", "forbidden", "that"], .deon .forbidden),
    (["it", "is", "not", "true", "that"], .notTrue),
    (["it", "is", "impossible", "that"], .impossible),
    (["it", "is", "possible", "that"], .possible),
    (["more", "than", "one"], .moreThanOne),
    (["the", "same"], .theSame),
    (["may", "cycle", "back", "to", "itself", "via", "one", "or", "more", "traversals", "through"], .cyclesBack),
    (["the", "data", "type", "of"], .dataTypeOf),
    (["at", "most", "one", "of", "the", "following", "holds"], .holds .atMostOne),
    (["exactly", "one", "of", "the", "following", "holds"], .holds .exactlyOne),
    (["at", "least", "one", "of", "the", "following", "holds"], .holds .atLeastOne),
    (["combination", "occurs", "at", "most", "once", "in", "the", "population", "of"], .combination),
    (["combination", "occurs", "at", "most", "once"], .combinationOnce),
    (["in", "each", "population", "of"], .inEachPopulationOf),
    (["are", "mutually", "exclusive", "subtypes", "of"], .mutuallyExclusiveSubtypesOf),
    (["the", "possible", "values", "of"], .possibleValuesOf),
    (["is", "an", "entity", "type"], .isAnEntityType),
    (["is", "a", "value", "type"], .isAValueType),
    (["is", "a", "subtype", "of"], .isASubtypeOf),
    (["is", "irreflexive"], .ring .irreflexive), (["is", "asymmetric"], .ring .asymmetric),
    (["is", "antisymmetric"], .ring .antisymmetric), (["is", "symmetric"], .ring .symmetric),
    (["is", "intransitive"], .ring .intransitive), (["is", "transitive"], .ring .transitive),
    (["is", "acyclic"], .ring .acyclic), (["is", "reflexive"], .ring .reflexive),
    (["for", "each"], .forEach),
    (["if", "and", "only", "if"], .iff), (["iff"], .iff),
    (["is", "the", "count", "of"], .aggOf .count), (["is", "the", "sum", "of"], .aggOf .sum),
    (["then", "that"], .thenThat),
    (["at", "most", "one"], .quant .atMostOne), (["exactly", "one"], .quant .exactlyOne),
    (["at", "least", "one"], .quant .atLeastOne) ]

structure St where
  start : Bool := true
  each : Bool := false
  /-- In a rule, a sentence that says "if" or "iff" or opens with "If some", "and" joins the rule's atoms, and so does
  "where", which opens a join path's conjunction in NORMA's verbalization ("where" and then "and"): its antecedents
  after the connective, and a join subset's consequent before it or after "then" (saysIf). -/
  ruled : Bool := false
  values : Bool := false
  /-- Within "It is possible that", where a clause opens: after it, and after a further clause's "that", "for some"
  opens the clause, binding the noun NORMA's possibility of a ring fact type says "that" (Kw.forSome). -/
  opened : Bool := false
  possible : Bool := false
  /-- Within an objectification's quoted reading: the word the closing quote ends ends it. -/
  quoting : Bool := false
  /-- Where a rule's antecedent opens: right after its "if", its "iff" or its "and", where "no" before a noun opens a
  denied antecedent (Q.no). -/
  clause : Bool := false

/-- Whether a sentence says a rule's connective, "if" or "iff": its "and" and "where" are then the conjunction wherever
they stand (St.ruled). -/
def saysIf (rs : List Raw) : Bool := rs.any fun
  | .w s => s.toLower == "if" || s.toLower == "iff"
  | _ => false

/-- Whether the next raw item is a word a double quote opens. -/
def opensQuote : List Raw → Bool
  | .w t :: _ => t.toList.head? == some '"'
  | _ => false

/-- The raw items with the double quote that opens the first word taken off it. -/
def unquote : List Raw → List Raw
  | .w t :: rest => if t.length ≤ 1 then rest else .w (String.ofList (t.toList.drop 1)) :: rest
  | rs => rs

/-- A bare numeral ("207", "-3", "2.5"): a value, as a quoted one is. -/
def isNumeral (s : String) : Bool :=
  let cs := s.toList
  let ds := if cs.head? == some '-' then cs.drop 1 else cs
  let i := ds.takeWhile Char.isDigit
  match ds.drop i.length with
  | [] => !i.isEmpty
  | '.' :: f => !i.isEmpty && !f.isEmpty && f.all Char.isDigit
  | _ => false

/-- The parser's tokens of one sentence's raw items. -/
partial def toks (st : St) : List Raw → List Tok
  | [] => []
  | .lit s :: rest => .lit s :: toks { st with start := false, opened := false, clause := false } rest
  | .ref s :: rest => .ref s :: toks { st with start := false, opened := false, clause := false } rest
  | .p ',' :: rest => .kw .comma :: toks { st with start := false, opened := false, clause := false } rest
  | .p ';' :: rest => .kw .semi :: toks { st with start := false, opened := false, clause := false } rest
  | .p '{' :: rest => .kw .lbrace :: toks { st with start := false, opened := false, clause := false } rest
  | .p '}' :: rest => .kw .rbrace :: toks { st with start := false, opened := false, clause := false } rest
  | .p _ :: rest => toks st rest
  | rs@(.w s :: rest) =>
    let st' := { st with start := false, opened := false, clause := false }
    -- "at least n and at most m", "at most n", "at least n"
    match opensWith ["at", "least"] rs with
    | some (n :: r1) =>
      match num? n, opensWith ["and", "at", "most"] r1 with
      | some a, some (m :: r2) =>
        match num? m with
        | some b => .kw (.quant (.between a b)) :: toks st' r2
        | none => fallback st st' s rest rs
      | some a, _ => if a != 1 then .kw (.quant (.atLeast a)) :: toks st' r1 else fallback st st' s rest rs
      | none, _ => fallback st st' s rest rs
    | _ =>
      match opensWith ["at", "most"] rs with
      | some (n :: r1) =>
        match num? n with
        | some a => if a != 1 then .kw (.quant (.atMost a)) :: toks st' r1 else fallback st st' s rest rs
        | none => fallback st st' s rest rs
      | _ => fallback st st' s rest rs
where
  fallback (st st' : St) (s : String) (rest : List Raw) (rs : List Raw) : List Tok :=
    match phrases.find? (fun p => match opensWith p.1 rs with | some r => phraseOK p.2 r | none => false) with
    | some (ps, k) =>
      let r := (opensWith ps rs).getD []
      let r := match k, r with
        | .holds _, .p ':' :: r' => r'
        | _, _ => r
      let st2 := match k with
        | .iff => { st' with ruled := true, clause := true }
        | .possibleValuesOf => { st' with values := true }
        | .possible => { st' with possible := true, opened := true }
        | .deon _ => st
        | _ => st'
      .kw k :: toks st2 r
    | none =>
      let l := low s
      if l == "objectifies" && opensQuote rest then .kw .objectifies :: toks { st' with quoting := true } (unquote rest)
      else if st.quoting && s.endsWith "\"" then
        let w := String.ofList s.toList.dropLast
        (if w.isEmpty then [] else [.word w]) ++ .kw .endQuote :: toks { st' with quoting := false } rest
      else if st.start && l == "each" then .kw .each :: toks { st' with each := true } rest
      else if st.start && l == "no" then .kw .no :: toks st' rest
      else if st.clause && l == "no" && capNext rest then .kw .no :: toks st' rest
      else if st.start && l == "if" && (match rest with | .w t :: _ => low t == "some" | _ => false) then
        .kw .ifSome :: toks { st' with ruled := true } (rest.drop 1)
      else if st.opened && l == "for" && (match rest with | .w t :: _ => low t == "some" | _ => false) then
        .kw .forSome :: toks st' (rest.drop 1)
      else if l == "that" then .kw .that :: toks { st' with opened := st.possible } rest
      else if l == "some" then (if st.each then .kw (.quant .some) else .kw .someKw) :: toks st' rest
      else if st.start && l == "if" then .kw .ifOpen :: toks { st' with ruled := true, clause := true } rest
      else if l == "if" then .kw .ifKw :: toks { st' with ruled := true, clause := true } rest
      else if (l == "and" || l == "where") && st.ruled then .kw .andKw :: toks { st' with clause := true } rest
      else if l == "are" && st.values then .kw .are :: toks st' rest
      else if s == "*" then .kw .derived :: toks st' rest
      else if s == "/" then .kw .slash :: toks st' rest
      else if isNumeral s then .lit s :: toks st' rest
      else
        let ds := s.toList.reverse.takeWhile Char.isDigit
        let stem := s.toList.take (s.length - ds.length)
        if !ds.isEmpty && (stem.getLast?.map Char.isAlpha).getD false then
          .word (String.ofList stem) :: .sub (String.ofList ds.reverse).toNat! :: toks st' rest
        else .word s :: toks st' rest

/-- A sentence's tokens with a modality said after its For-list read before the For-list. Halpin's verbalization of a
deontic constraint appends the modality to the For-list,
  `For each Translator, it is obligatory that some Language is known by that Translator`
and NORMA's verbalizer writes the same constraint with the modality first,
  `It is obligatory that for each Translator, some Language is known by that Translator`
The For-list is words and commas. -/
def modalFirst (ts : List Tok) : List Tok :=
  match ts with
  | .kw .forEach :: rest =>
    match split rest [] with
    | some (pre, d, post) => .kw (.deon d) :: .kw .forEach :: pre ++ .kw .comma :: post
    | none => ts
  | _ => ts
where
  /-- The For-list's tokens before the comma the modality follows, the modality, and the tokens after it. -/
  split : List Tok → List Tok → Option (List Tok × Deon × List Tok)
    | .kw .comma :: .kw (.deon d) :: post, acc => some (acc.reverse, d, post)
    | .word w :: r, acc => split r (.word w :: acc)
    | .sub n :: r, acc => split r (.sub n :: acc)
    | .kw .comma :: r, acc => split r (.kw .comma :: acc)
    | _, _ => none

/-- The text with each HTML comment, <!-- to -->, taken out and a paragraph break left in its place. -/
partial def stripComments (text : String) : String :=
  match text.splitOn "<!--" with
  | [] => text
  | first :: rest =>
    first ++ String.join (rest.map fun seg =>
      match seg.splitOn "-->" with
      | [_] => "\n\n"
      | _ :: after => "\n\n" ++ "-->".intercalate after
      | [] => "\n\n")


/-- The mark a semi-derived fact type's sentence ends in once derivedMark has moved it before the period. -/
def semiMark : String := " +"

/-- A sentence with its semi-derived mark taken off. -/
def semiBase (s : String) : String :=
  if s.endsWith semiMark then String.ofList (s.toList.take (s.length - semiMark.length)) else s

/-- The derived declaration a semi-derived fact type's asserted one is read with: a fact type declared both asserted
and derived, whose rules the core compiles as a derived one's and tests none of. -/
def derivedTwin : Obj → Option Obj
  | .factType r false => some (.factType r true)
  | .readings r as false => some (.readings r as true)
  | _ => none

/-- The reading a rule's consequent is said in. -/
def consequentOf : Obj → Option Verbalization.BReading
  | .rule _ c _ => some c
  | .drule _ c _ => some c.r
  | .agg _ c .. => some c.r
  | _ => none

/-- The reading a fact type is declared in, given a reading of it: the reading itself where a sentence declares it, or
the declared reading of the first alternate it is whose roles it permutes, as Join.resolve reads it. -/
def primaryOf (ds : List Verbalization.BReading) (as : List (Verbalization.BReading × Verbalization.BReading))
    (c : Verbalization.BReading) : Option Verbalization.BReading :=
  if ds.contains c then some c
  else (as.find? fun pa => pa.2 == c && ds.contains pa.1 && (Core.Join.permOf pa.1 pa.2).isSome).map (·.1)

/-- A declaration read where a rule marks the fact type fully derived: a sentence declaring one of those fact types
asserted declares it derived. -/
def fullyDerived (fs : List Verbalization.BReading) : Obj → Obj
  | .factType r false => .factType r (fs.contains r)
  | .readings r as false => .readings r as (fs.contains r)
  | o => o

/-- A fact type's derivation mark is written after its period, at the end of its line: "A has B. *" (derived) or "**"
(derived and stored) is moved before the period, where the parser reads it as derived; "+" or "++" (semi-derived, and
semi-derived and stored: its facts are those entered together with those its rules derive) is moved before the period
as semiMark, and the sentence is read as declaring the fact type both asserted and derived (derivedTwin). A rule written
with a derivation mark at its start (`* A R B iff …`, `+ A R B if …`, the derivation patterns of the metamodel's
verbalization) marks the fact type its consequent names: fully derived, each sentence declaring it asserted is read as
declaring it derived (fullyDerived); semi-derived, it is declared asserted and derived besides. A fact type marked
semi-derived anywhere is declared both, whatever else marks it: its facts may be entered, so no rule derives it
alone. -/
def derivedMark (t : String) : String :=
  let cut (m : String) := String.ofList (t.toList.take (t.length - m.length - 2))
  if t.endsWith ". **" then cut "**" ++ " *."
  else if t.endsWith ". *" then cut "*" ++ " *."
  else if t.endsWith ". ++" then cut "++" ++ semiMark ++ "."
  else if t.endsWith ". +" then cut "+" ++ semiMark ++ "."
  else t

/-- The sentences of a markdown file: its prose outside code fences, headings, tables and comments, joined by
paragraph and split where a period ends a sentence outside a quoted literal. -/
def sentences (text0 : String) : List String := Id.run do
  let text := stripComments text0
  let mut paras : Array String := #[]
  let mut cur := ""
  let mut fence := false
  for line in text.splitOn "\n" do
    let t := derivedMark (trimS line)
    if t.startsWith "```" then
      fence := !fence
      if cur != "" then paras := paras.push cur; cur := ""
      continue
    if fence then continue
    if t.isEmpty || t.startsWith "#" || t.startsWith "|" || t.startsWith ">" || t.startsWith "<!--" then
      if cur != "" then paras := paras.push cur; cur := ""
      continue
    cur := if cur == "" then t else cur ++ " " ++ t
  if cur != "" then paras := paras.push cur
  let mut out : Array String := #[]
  for p in paras do
    let cs := p.toList
    let mut s : List Char := []
    let mut quoted := false
    let mut prev := ' '
    let mut i := 0
    let arr := cs.toArray
    while i < arr.size do
      let c := arr[i]!
      if c == '\'' && (quoted || !prev.isAlphanum) then quoted := !quoted
      if c == '.' && !quoted && (i + 1 == arr.size || arr[i + 1]!.isWhitespace) then
        let sent := trimS (String.ofList s.reverse)
        if !sent.isEmpty then out := out.push sent
        s := []
      else
        s := c :: s
      prev := c
      i := i + 1
    let sent := trimS (String.ofList s.reverse)
    if !sent.isEmpty then out := out.push sent
  return out.toList

/-- A sentence's derivation mark at its start ("*", "**", "+" or "++", or none, the empty string) and its raw
items with its leading marks, those and a list item's, taken off. -/
def body (s : String) : String × List Raw :=
  let marks := ["*", "**", "++", "+", "-->", "-"]
  let r := rawLex s.toList
  let m := r.takeWhile fun | .w t => marks.contains t | _ => false
  ((m.filterMap fun | .w t => if t != "-->" && t != "-" then some t else none | _ => none).headD "", r.drop m.length)

def kind : Obj → String
  | .entityType .. => "entity type"
  | .valueType .. => "value type"
  | .subtype .. => "subtype"
  | .exclusiveSubtypes .. => "exclusive subtypes"
  | .values .. => "values"
  | .fact .. => "fact"
  | .factType _ true => "fact type (derived)"
  | .factType _ false => "fact type"
  | .quantified .. => "quantified"
  | .combination .. => "combination"
  | .ring .. => "ring"
  | .choice .. => "choice"
  | .forEach .. => "for each"
  | .disj true _ [_] => "mandatory on one role (each)"
  | .disj true .. => "disjunctive mandatory (each)"
  | .disj false .. => "disjunctive mandatory (for each)"
  | .rule true .. => "rule (iff)"
  | .rule false .. => "rule (if)"
  | .deontic _ o => "deontic " ++ kind o
  | .drule true .. => "bound rule (iff)"
  | .readings .. => "fact type (readings)"
  | .drule false .. => "bound rule (if)"
  | .jrule true .. => "join equality (iff)"
  | .jrule false .. => "join subset (if)"
  | .agg true _ _ .count .. => "aggregate count (iff)"
  | .agg false _ _ .count .. => "aggregate count (if)"
  | .agg true _ _ .sum .. => "aggregate sum (iff)"
  | .agg false _ _ .sum .. => "aggregate sum (if)"
  | .impossible true _ => "prohibition of facts said together"
  | .impossible false _ => "facts said together, impossible"
  | .choiceOf .. => "choice over roles"
  | .dataType .. => "data type"
  | .possible .. => "possibility"
  | .objectifies .. => "objectification"

/-- A refused sentence's shape. -/
def shape (ts : List Tok) (marked : Bool) : String :=
  let opener := match ts with
    | .kw .each :: _ => "Each"
    | .kw .forEach :: _ => "For each"
    | .kw .ifSome :: _ => "If some"
    | .kw (.deon _) :: _ => "It is (deontic)"
    | .kw .possibleValuesOf :: _ => "The possible values"
    | .kw .lbrace :: _ => "{...}"
    | .kw .possible :: _ => "It is possible"
    | .kw .impossible :: _ => "It is impossible"
    | .kw .no :: _ => "No"
    | .kw .ifOpen :: _ => "If"
    | .kw .inEachPopulationOf :: _ => "In each population of"
    | _ => if marked then "marked rule" else "plain"
  let has (p : Tok → Bool) := ts.any p
  let lit := has fun | .lit _ => true | _ => false
  let that := has fun | .kw .that => true | _ => false
  let some' := has fun | .kw .someKw => true | .kw (.quant .some) => true | _ => false
  let iff := has fun | .kw .iff => true | _ => false
  let ifk := has fun | .kw .ifKw => true | _ => false
  opener ++ (if lit then " +literal" else "") ++ (if that then " +that" else "") ++ (if some' then " +some" else "")
    ++ (if iff then " +iff" else "") ++ (if ifk then " +if" else "")

/-- The value types a general reference mode names, each part of it whose first word is capitalized, its dot dropped:
`(.Order Id)` names Order Id, and `(.Hexagram, .Position)` Hexagram and Position. A popular mode (`.id`, `.name`) names
none. -/
def modeNouns (m : String) : List Words :=
  ((m.splitToList fun c => c == ',' || c == '+').map fun p =>
    (((p.splitOn " ").filter (!·.isEmpty)).map Core.undot).filter (!·.isEmpty)).filter fun w =>
      match w.head? >>= (·.toList.head?) with
      | some c => c.isUpper
      | none => false

def nouns (ts : List Tok) : List Words :=
  let ws := ts.filterMap fun | .word w => some w | _ => none
  let before (k : Kw) := (ts.takeWhile (· != .kw k)).filterMap fun | .word w => some w | _ => none
  if ts.contains (.kw .isAnEntityType) then
    ws :: ts.flatMap fun | .ref m => modeNouns m | _ => []
  else if ts.contains (.kw .isAValueType) then [ws]
  else if ts.contains (.kw .isASubtypeOf) then
    let a := before .isASubtypeOf
    [a, ws.drop a.length]
  else if ts.contains (.kw .objectifies) then [before .objectifies]
  else []

/-- Whether a sentence is marked derived: fully (`*`, `**`) or in part (`+`, `++`). -/
def markedDerived (m : String) : Bool := m == "*" || m == "**" || m == "+" || m == "++"

/-- The nouns a subtype's definition, said derived, names: its subtype and its supertype
(Verbalization.definedSubtype). -/
def definedNouns (m : String) (ts : List Tok) : List Words :=
  if markedDerived m then
    match Verbalization.definedSubtype ts with
    | some (a, b, _) => [a, b]
    | none => []
  else []

/-- A path with its `.` and `..` segments resolved and its separators forward slashes. -/
def normPath (p : String) : String :=
  "/".intercalate (((p.replace "\\" "/").splitOn "/").foldl (fun acc s =>
    if s == "." || (s == "" && !acc.isEmpty) then acc
    else if s == ".." && !acc.isEmpty && acc.getLast! != ".." then acc.dropLast
    else acc ++ [s]) [])

/-- The reading files of a directory: the names holding ".md" but README.md and CLAUDE.md, core.md first and the rest
in order of name. -/
def readingsIn (d : String) : IO (List String) := do
  if !(← System.FilePath.isDir d) then return []
  let mut ns : List String := []
  for e in ← System.FilePath.readDir d do
    if (e.fileName.splitOn ".md").length > 1 && e.fileName != "README.md" && e.fileName != "CLAUDE.md" &&
        !(← e.path.isDir) then
      ns := ns ++ [e.fileName]
  let rest := ((ns.filter (· != "core.md")).toArray.qsort (· < ·)).toList
  return ((if ns.contains "core.md" then ["core.md"] else []) ++ rest).map (d ++ "/" ++ ·)

/-- The string literals of a JSON text that starts inside an object, in order, to that object's close. -/
def jsonStrings (cs : List Char) : List String := Id.run do
  let mut out : List String := []
  let mut cur : Option String := none
  let mut esc := false
  let mut depth : Nat := 0
  for c in cs do
    match cur with
    | some s =>
      if esc then
        cur := some (s.push c)
        esc := false
      else if c == '\\' then esc := true
      else if c == '"' then
        out := out ++ [s]
        cur := none
      else cur := some (s.push c)
    | none =>
      if c == '"' then cur := some ""
      else if c == '{' then depth := depth + 1
      else if c == '}' then
        if depth == 0 then break
        depth := depth - 1
  return out

/-- A package's dependencies on packages on disk: each value of its package.json's dependencies that starts with
"file:", resolved against the package, in the order the file lists them. -/
def fileDeps (p : String) : IO (List String) := do
  let f : System.FilePath := p ++ "/package.json"
  if !(← f.pathExists) then return []
  let parts := (← IO.FS.readFile f).splitOn "\"dependencies\""
  match parts.drop 1 |>.find? (fun t => (t.toList.dropWhile Char.isWhitespace).head? == some ':') with
  | some rest =>
    let ss := jsonStrings ((rest.toList.dropWhile (· != '{')).drop 1)
    return ((List.range (ss.length / 2)).filterMap fun i => match ss[2 * i + 1]? with
      | some v => if v.startsWith "file:" then some (normPath (p ++ "/" ++ v.drop 5)) else none
      | none => none)
  | none => return []

/-- A package's .env as the census reads it: each line that is a sentence (it ends with a period and assigns nothing)
with every quoted value in it masked as ⟦env:o:n⟧, the value's byte offset and length in the file, and each other line
blank, so that no value of it is parsed or printed; with how many lines that are not sentences were left unread. A
quote is a value's as `sentences` reads it: one after a letter or a digit is an apostrophe. -/
def maskEnv (text : String) : String × Nat := Id.run do
  let mut out : Array String := #[]
  let mut skipped := 0
  let mut base := 0
  for line in text.splitOn "\n" do
    let mut masked := ""
    let mut quoted := false
    let mut assigns := false
    let mut prev := ' '
    let mut pos := base
    let mut start := 0
    for c in line.toList do
      if c == '\'' && (quoted || !prev.isAlphanum) then
        if quoted then masked := masked ++ s!"⟦env:{start}:{pos - start}⟧'"
        else
          masked := masked.push c
          start := pos + 1
        quoted := !quoted
      else if !quoted then
        if c == '=' then assigns := true
        masked := masked.push c
      pos := pos + c.utf8Size
      prev := c
    let t := trimS line
    if t.isEmpty || t.startsWith "#" then out := out.push ""
    else if assigns || quoted || !(trimS masked).endsWith "." then
      out := out.push ""
      skipped := skipped + 1
    else out := out.push masked
    base := base + line.utf8ByteSize + 1
  return ("\n".intercalate out.toList, skipped)

/-- The place a value that is one mask ⟦env:o:n⟧ stands for: its byte offset and length in the .env. -/
def envRef (v : String) : Option (Nat × Nat) :=
  if v.startsWith "⟦env:" && v.endsWith "⟧" then
    match (String.ofList (v.toList.drop 5).dropLast).splitOn ":" with
    | [o, n] => match o.toNat?, n.toNat? with
      | some o, some n => some (o, n)
      | _, _ => none
    | _ => none
  else none

/-- A value with each mask ⟦env:o:n⟧ in it replaced by the text of the .env (its bytes) the mask stands for. -/
def unmaskEnv (env : ByteArray) (v : String) : String :=
  match v.splitOn "⟦env:" with
  | first :: rest@(_ :: _) => first ++ String.join (rest.map fun part =>
      match part.splitOn "⟧" with
      | spec :: after@(_ :: _) => match envRef ("⟦env:" ++ spec ++ "⟧") with
        | some (o, n) => (String.fromUTF8? (env.extract o (o + n))).getD "" ++ "⟧".intercalate after
        | none => "⟦env:" ++ part
      | _ => "⟦env:" ++ part)
  | _ => v

/-- A package's reading files as an app's check composes them: the closure of the package over its dependencies on
packages on disk, each package's own directory and then its readings directory, and the metamodel's last. -/
def packageFiles (pkg mm : String) : IO (List String) := do
  let mut seen : List String := []
  let mut queue : List String := [normPath pkg]
  let mut files : List String := []
  for _ in [0:1000] do
    match queue with
    | [] => break
    | p :: q =>
      queue := q
      if !seen.contains p then
        seen := seen ++ [p]
        files := files ++ (← readingsIn p) ++ (← readingsIn (p ++ "/readings"))
        queue := queue ++ (← fileDeps p)
  let m := normPath mm
  return ((files.filter fun f => !f.startsWith m) ++ (← readingsIn m)).eraseDups

/-- The metamodel's directory: CENSUS_METAMODEL where it is set, else the metamodel directory of the first directory
above the census's own executable that holds one. -/
def metamodelDir : IO String := do
  if let some m ← IO.getEnv "CENSUS_METAMODEL" then return normPath m
  let mut d : System.FilePath := (← IO.appPath).parent.getD "."
  for _ in [0:12] do
    if ← (d / "metamodel").isDir then return normPath (d / "metamodel").toString
    match d.parent with
    | some q => d := q
    | none => break
  return ""

partial def mdFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  if ← p.isDir then
    let mut out := #[]
    for e in ← p.readDir do
      out := out ++ (← mdFiles e.path)
    return out
  else if p.extension == some "md" then return #[p] else return #[]

/-- Whether a sentence binds no variable: it holds none of the keywords that introduce or join one ("some", "if", "iff",
"For each", "then that", "it is not true that", a rule's "and"), so a "that" in it can only be predicate text. -/
def bindsNone (ts : List Tok) : Bool :=
  ts.all fun
    | .kw .someKw | .kw (.quant .some) | .kw .ifSome | .kw .thenThat | .kw .ifKw | .kw .iff | .kw .forEach
    | .kw .notTrue | .kw .andKw => false
    | _ => true

/-- The objects whose readings a "that" can only be predicate text of: a declaration, a fact, and a quantified or
combination constraint, under a modality or not. -/
def thatText : Obj → Bool
  | .factType .. | .fact .. | .readings .. | .quantified .. | .combination .. => true
  | .deontic _ o => thatText o
  | _ => false

/-- A sentence's tokens with each "or" read as the keyword between a disjunctive mandatory's clauses. -/
def orKws (ts : List Tok) : List Tok := ts.map fun t => if t == .word "or" then .kw .orKw else t

/-- A sentence the parser refuses, read as a disjunctive mandatory: the parser's object for it with each "or" read as
the keyword between the clauses, under a modality or not, where every clause names a role of its noun in a reading res
declares and says each other role with "some" (Core.disjRoles). A sentence whose "or" is inside one declared reading is
not read so: `Each Light is on or off`, where `Light is on or off` is the reading declared. -/
def disjunctiveIn (S : Segmenter) (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat)))
    (ts : List Tok) : Option Obj :=
  if ts.contains (.word "or") then
    (Verbalization.parse S (orKws ts)).filter fun
      | .disj e x as | .deontic _ (.disj e x as) => (Core.disjRoles res e x as).isSome
      | _ => false
  else none

/-- The parser's object for a sentence. Where the parser refuses it and it binds no variable, a "that" in it is
predicate text (`Component holds Quantity live rules that divide by a bound value`): the parser's object for it with
each "that" read as a word, where that object is one whose readings a "that" can only be text of. A sentence the parser
reads is read as it is. -/
def parseSentence (S : Segmenter) (ts : List Tok) : Option Obj :=
  match Verbalization.parse S ts with
  | some o => some o
  | none =>
    if bindsNone ts && ts.contains (.kw .that) then
      (Verbalization.parse S (ts.map fun t => if t == .kw .that then .word "that" else t)).filter thatText
    else none

/-- Whether an object is a mandatory on one role, said as one clause (Verbalization.parseDisjEach), under a modality or
not. -/
def oneRole : Obj → Bool
  | .disj _ _ [_] | .deontic _ (.disj _ _ [_]) => true
  | _ => false

/-- A sentence the parser reads as a mandatory on one role, read so where its clause names a role of its noun in a
reading res declares (Core.disjRoles). Whether it does is known once every declaration is read; one that does not is
tried as a restricted constraint and as a disjunctive mandatory. -/
def oneRoleIn (S : Segmenter) (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat)))
    (ts : List Tok) : Option Obj :=
  (parseSentence S ts).filter fun
    | .disj e x as | .deontic _ (.disj e x as) => as.length == 1 && (Core.disjRoles res e x as).isSome
    | _ => false

def bump (m : Std.HashMap String (Nat × String)) (k ex : String) : Std.HashMap String (Nat × String) :=
  match m.get? k with
  | some (n, e) => m.insert k (n + 1, e)
  | none => m.insert k (1, ex)

/-- Each constraint of the schema in the order a refusal lists its violations (uniqueness, mandatory, the rules that
must derive nothing, external uniqueness), named by its kind and the fact types it reads, so that a refusal says which
constraint each violation breaks. -/
def cnames (S : Core.CSchema) : List String :=
  S.ucs.map (fun u => s!"uniqueness of {u.1} over roles {u.2}") ++
    S.mcs.map (fun m => s!"mandatory: each object at role {m.2.2} of {m.2.1} plays one of " ++
      ", ".intercalate (m.1.map fun kj => s!"role {kj.2} of {kj.1}")) ++
      S.tests.map (fun q => s!"{q.head} over {q.legs.map (·.ft)}") ++
        S.xucs.map fun x => s!"external uniqueness {x.head} over {x.legs.map (·.ft)}"

/-- A reading with each role's bound adjective said bare, as part of the text before its noun. -/
def bareOf (r : Verbalization.BReading) : Verbalization.BReading :=
  { r with mids := r.mids.map fun m => (m.1 ++ m.2.1, [], m.2.2) }

/-- A clause's reading where no fact type declares it but it says a declared reading's bound adjectives bare: that
declared reading, whose roles are the clause's in the same order, since Halpin's hyphen binds an adjective to a role's
noun and moves no role ("App has navigable Domain" reads "App has navigable- Domain"). Any other reading is itself. -/
def bindBare (ds : List Verbalization.BReading) (r : Verbalization.BReading) : Verbalization.BReading :=
  if ds.contains r then r else (ds.find? fun d => d.mids.any (!·.2.1.isEmpty) && bareOf d == r).getD r

/-- An atom whose reading bindBare reads. -/
def bindAtom (ds : List Verbalization.BReading) (a : Verbalization.Atom) : Verbalization.Atom :=
  { a with r := bindBare ds a.r }

/-- Each clause of a rule, a join subset, an aggregate, a prohibition, a For-each sentence, a disjunctive mandatory, a
choice over the roles of fact types or facts said, its reading read by bindBare. -/
def bindClauses (ds : List Verbalization.BReading) : Verbalization.Obj → Verbalization.Obj
  | .rule i c as => .rule i (bindBare ds c) (as.map fun p => (p.1, bindBare ds p.2))
  | .drule i c as => .drule i (bindAtom ds c) (as.map fun p => (p.1, bindAtom ds p.2))
  | .jrule i cs as => .jrule i (cs.map (bindAtom ds)) (as.map fun p => (p.1, bindAtom ds p.2))
  | .agg i c v f x as => .agg i (bindAtom ds c) v f x (as.map fun p => (p.1, bindAtom ds p.2))
  | .impossible d as => .impossible d (as.map (bindAtom ds))
  | .forEach xs x a => .forEach xs x (bindAtom ds a)
  | .disj e x as => .disj e x (as.map (bindAtom ds))
  | .choiceOf h xs x as => .choiceOf h xs x (as.map (bindAtom ds))
  | .deontic d o => .deontic d (bindClauses ds o)
  | .fact r vs => .fact (bindBare ds r) vs
  | o => o

/-- Each choice of one member from each list, in order. -/
def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (prodL rest).map (x :: ·)

/-- The Domain a sentence names where it says `Domain 'X' has Description '…'` or `Domain 'X' has Access '…'`. -/
def domainOf (s : String) : Option String :=
  if s.startsWith "Domain '" then
    let rest := (s.drop 8).toString
    let name := (rest.takeWhile (· != '\'')).toString
    let after := (rest.drop (name.length + 1)).toString
    if after.startsWith " has Description '" || after.startsWith " has Access '" then some name else none
  else none

end Census

open Census in
def main (args : List String) : IO UInt32 := do
  let mut files : Array System.FilePath := #[]
  let mut envFile : Option String := none
  -- a directory holding a package.json is a package, read as an app's check composes it (packageFiles)
  for a in args do
    if !(← System.FilePath.pathExists a) then
      IO.eprintln s!"no such file or directory: {a}"
      return 1
    if ← (System.FilePath.mk a / "package.json").pathExists then
      files := files ++ ((← packageFiles a (← metamodelDir)).map System.FilePath.mk).toArray
      if ← (System.FilePath.mk a / ".env").pathExists then envFile := some (normPath (a ++ "/.env"))
    else files := files ++ (← mdFiles a)
  let mut sents : Array (String × String × List Tok) := #[]
  -- each sentence's Domain: that of the first file it is said in, the Domain its first `Domain 'X' has Description` or
  -- `has Access` sentence names
  let mut fileDom : Std.HashMap String String := {}
  for f in files do
    let ss := sentences (← IO.FS.readFile f)
    let d? := ss.findSome? domainOf
    for s in ss do
      let (m, raw) := body (semiBase s)
      sents := sents.push (s, m, modalFirst (toks { ruled := saysIf raw } raw))
      if let some d := d? then
        if !fileDom.contains s then fileDom := fileDom.insert s d
  -- the package's .env: its sentences read with every value masked (maskEnv), and its bytes kept to unmask each value
  -- the store does not take sealed, once the facts it says are read
  let mut envBytes : ByteArray := .empty
  if let some e := envFile then
    let text ← IO.FS.readFile e
    let (masked, skipped) := maskEnv text
    let ss := sentences masked
    for s in ss do
      let (m, raw) := body (semiBase s)
      sents := sents.push (s, m, modalFirst (toks { ruled := saysIf raw } raw))
    envBytes := text.toUTF8
    IO.println (s!"env: {ss.length} sentences of the package's .env read with their values masked, {skipped} " ++
      "lines that are not sentences left unread")
  let vocab : List Words :=
    (sents.toList.flatMap fun (_, m, ts) => nouns ts ++ definedNouns m ts).filter (!·.isEmpty) |>.eraseDups
  let S := Verbalization.vocabulary vocab
  let t0 ← IO.monoMsNow
  let timed := (← IO.getEnv "CENSUS_TIME").isSome
  let mark (what : String) : IO Unit := do
    if timed then IO.eprintln s!"{what} at {(← IO.monoMsNow) - t0} ms"
  let mut ok : Std.HashMap String (Nat × String) := {}
  let mut bad : Std.HashMap String (Nat × String) := {}
  let mut objs : Array Obj := #[]
  let dump ← IO.getEnv "CENSUS_DUMP"
  let mut dumped : Array String := #[]
  let mut said : Array (String × Verbalization.Obj) := #[]
  let mut twins : Array Obj := #[]
  let mut full : Array Verbalization.BReading := #[]
  let mut semi : Array Verbalization.BReading := #[]
  let mut refused : Array (String × String × List Tok) := #[]
  let mut nDefined := 0
  for (s, m, ts) in sents do
    match (parseSentence S ts).filter (!oneRole ·) with
    | some o =>
      ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o)
      if s.endsWith semiMark then twins := twins ++ (derivedTwin o).toArray
      if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
      if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
    | none =>
      -- a subtype's definition, said derived, declares its subtype (Verbalization.definedSubtypeOf)
      match if markedDerived m then Verbalization.definedSubtypeOf S ts else none with
      | some o => ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o); nDefined := nDefined + 1
      | none => refused := refused.push (s, m, ts)
  -- a restricted constraint (`Each A that P Q`) is read where the readings the corpus declares end its restriction, a
  -- rule or facts said together whose clauses say a relative "that" with each relative clause a fact of its own
  -- (Verbalization.relative), and a mandatory on one role or a disjunctive mandatory where they name each clause's role
  let res0 := Core.resolveIn (Core.namedOf objs.toList) (Core.altsOf objs.toList)
  let mut nRestricted := 0
  let mut nRelative := 0
  for (s, m, ts) in refused do
    match Core.restrictedIn S res0 ts with
    | some o =>
      ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o); nRestricted := nRestricted + 1
      if dump == some "restricted" then
        dumped := dumped.push s!"{s}\t{(Core.atomsOf o).map fun a => " ".intercalate a.r.words}"
      if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
      if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
    | none =>
      match Verbalization.relative S ts with
      | some o =>
        ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o); nRelative := nRelative + 1
        if dump == some "relative" then
          let atoms := match o with
            | .impossible _ as => as
            | o => Core.atomsOf o
          dumped := dumped.push s!"{s}\t{atoms.map fun a => " ".intercalate a.r.words}"
        if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
        if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
      | none =>
        match (oneRoleIn S res0 ts).orElse fun _ => disjunctiveIn S res0 ts with
        | some o => ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o)
        | none =>
          bad := bump bad (shape ts (m != "")) s
          if dump == some (shape ts (m != "")) || dump == some "all" then dumped := dumped.push s
  -- a fact type marked semi-derived anywhere is declared both asserted and derived, and one marked fully derived and
  -- nowhere semi-derived has its declarations read derived where they stand; a declaration added comes after every
  -- other, so it names no fact type and moves no other's name
  let ds0 := Core.declared objs.toList
  let as0 := Core.altsOf objs.toList
  let ss := (semi.filterMap (primaryOf ds0 as0)).toList
  let sp := ss ++ twins.toList.filterMap fun
    | .factType r _ => some r
    | .readings r _ _ => some r
    | _ => none
  let fs := (full.filterMap (primaryOf ds0 as0)).toList.filter (!sp.contains ·)
  objs := objs.map (fullyDerived fs) ++ twins ++
    (ss.flatMap fun d => [Obj.factType d false, Obj.factType d true]).toArray
  -- a compound reference scheme is read as the sentences it abbreviates, those the corpus does not say added after
  -- every other
  let nSaid := objs.size
  let nSchemes := (objs.toList.filter fun o => match o with
    | .entityType _ m => !(Core.refParts m).isEmpty
    | _ => false).length
  if dump == some "compound" then
    for o in objs do
      match o with
      | .entityType n m =>
        let cs := Core.refParts m
        if !cs.isEmpty then
          let imp := Core.compoundOf objs.toList o
          let ambiguous := (cs.mapM (Core.partReading (Core.declared objs.toList) n)).isNone
          let gives := if ambiguous then "ambiguous"
            else s!"{imp.length} implied, {(imp.filter (!objs.contains ·)).length} unsaid"
          dumped := dumped.push s!"COMPOUND\t{" ".intercalate n}\t{cs.map (" ".intercalate ·)}\t{gives}"
      | _ => pure ()
  objs := (Core.withCompounds objs.toList).toArray
  -- a clause that says a declared reading's bound adjectives bare reads that reading (bindClauses)
  let dsB := Core.declared objs.toList ++ (Core.altsOf objs.toList).map (·.2)
  let nBare := (objs.toList.filter fun o => bindClauses dsB o != o).length
  objs := objs.map (bindClauses dsB)
  if timed then IO.eprintln s!"parse {(← IO.monoMsNow) - t0} ms"
  let sch := Core.schemaOfFast objs.toList
  if timed then IO.eprintln s!"the schema read: {sch.rules.length} rules at {(← IO.monoMsNow) - t0} ms"
  let nOk := ok.fold (fun n _ v => n + v.1) 0
  let nBad := bad.fold (fun n _ v => n + v.1) 0
  IO.println s!"files {files.size}, sentences {sents.size}, nouns {vocab.length}"
  IO.println s!"parsed {nOk}, refused {nBad}"
  IO.println s!"sentences a clause of which says a declared reading's bound adjective bare: {nBare}"
  IO.println s!"restricted constraints read where the declared readings end their restriction: {nRestricted}"
  IO.println s!"rules and facts said together read with each relative clause a fact of its own: {nRelative}"
  IO.println s!"subtype definitions read as the subtype they declare: {nDefined}"
  IO.println (s!"compound reference schemes: {nSchemes}, abbreviating {objs.size - nSaid} sentences the corpus " ++
    "does not say")
  -- CSDP step 1: each fact a sentence says is read into the fact type its reading names (Core.instanceOf, which
  -- resolves the reading against the declarations alone, read as Core.instanceOfIn over them named once), or listed
  -- unread (Core.unreadOf)
  let decls := objs.toList.filter fun o => match o with | .factType _ _ => true | .readings _ _ _ => true | _ => false
  let saidFacts := objs.toList.filter fun o => match o with | .fact _ _ => true | _ => false
  let nmD := Core.namedOf decls
  let asD := Core.altsOf decls
  let unread := saidFacts.filter fun o => (Core.instanceOfIn nmD asD o).isNone
  let arityOff := unread.filter fun o => match o with
    | .fact r vs => vs.length != (Core.Join.nounsOf r).length
    | _ => false
  IO.println (s!"facts said: {saidFacts.length}; read into their declared fact types: " ++
    s!"{saidFacts.length - unread.length}; unread: {unread.length} ({arityOff.length} with a number of values their " ++
    s!"reading does not have, {unread.length - arityOff.length} in a reading that names no fact type)")
  mark "the facts said read"
  if dump == some "unread" then
    for o in unread do
      match o with
      | .fact r vs => IO.println s!"UNREAD\t{(Core.Join.nounsOf r).map (" ".intercalate ·)}\t{vs}"
      | _ => pure ()
  IO.println "\nparsed, by kind:"
  for (k, n, _) in ok.toList.toArray.qsort (fun a b => a.2.1 > b.2.1) do
    IO.println s!"  {n}\t{k}"
  IO.println "\nrefused, by shape (an example of each):"
  for (k, n, e) in bad.toList.toArray.qsort (fun a b => a.2.1 > b.2.1) do
    IO.println s!"  {n}\t{k}\n\t\t{e.take 160}"
  IO.println (s!"\ncompiled by the core: {sch.ucs.length} uniqueness, {sch.xucs.length} external uniqueness, " ++
    s!"{sch.mcs.length} mandatory, {sch.subs.length} join subsets, " ++
    s!"{sch.rules.length} join rules, {sch.tests.length} membership tests, {sch.lits.length} literal facts")
  let ar := (Core.declared objs.toList).eraseDups.map fun r => r.mids.length + 1
  IO.println s!"declared fact types by arity: {(List.range 6).map fun k => (k, (ar.filter (· == k)).length)}, more {(ar.filter (· > 5)).length}"
  if timed then IO.eprintln s!"schema {(← IO.monoMsNow) - t0} ms"
  let nJ := objs.toList.filter fun o => match o with | .jrule .. => true | _ => false
  IO.println s!"join subset sentences: {nJ.length}, compiled to {sch.subs.length} pairs of joins"
  let drs := objs.toList.filter fun o => match o with | .drule .. => true | _ => false
  let ds := Core.declared objs.toList
  let nm := Core.namedOf objs.toList
  let as := Core.altsOf objs.toList
  let sp := Core.Join.subPairs objs.toList
  let res := Core.resolveIn nm as
  let jr := Core.Join.jruleOfIn sp res
  let js := drs.filterMap jr
  let jok := js.filter fun p => Core.Join.positiveB p.2 && Core.Join.safeB p.2
  let neg := js.filter fun p => !Core.Join.positiveB p.2
  let dk := Core.declsIn nm objs.toList
  let dHead := drs.filter fun o => match o with
    | .drule _ c _ => (jr o).isSome && Core.derivedD nm as dk c.r
    | _ => false
  let rj := js.filter fun p => Core.roundJoin p.2
  IO.println s!"joins over a consequent declared derived: {dHead.length}; no object type leg: {rj.length}"
  mark "joins read"
  let sr := sch.rules
  let srNeg := sr.filter fun r => !Core.Join.positiveB r
  let srHeads := Core.ruleHeads sr
  let srLower := srNeg.filter fun r => r.legs.any fun l => l.neg && srHeads.contains l.ft
  IO.println (s!"the core's join rules: {sr.length - srNeg.length} with every leg said, " ++
    s!"{srNeg.length - srLower.length} with each denied leg over a fact type no rule derives, " ++
    s!"{srLower.length} denying one a lower stratum derives")
  mark "the core's join rules"
  let fw := (objs.toList.map Core.boundOf).filter fun o => match o, jr o with
    | .drule _ c _, some (_, r) => Core.assertedOnlyD nm as dk c.r && Core.factLegs r && Core.testable r
    | _, _ => false
  let vals := Core.valsOf objs.toList
  let pl := Core.playedIn (Core.roleTable nm objs.toList)
  let vt := Core.valTestsOfV pl vals
  let rings := objs.toList.filter fun o => match o with | .ring .. => true | _ => false
  let rt := (rings.flatMap (Core.ringOfD nm as)).eraseDups
  let choices := objs.toList.filter fun o => match o with | .choice .. => true | _ => false
  let ct := choices.flatMap (Core.choiceOfIn res dk pl)
  let disjs := objs.toList.filter fun o => match o with | .disj .. => true | _ => false
  let dt := disjs.flatMap (Core.choiceOfIn res dk pl)
  let deonDisjs := objs.toList.filter fun o => match o with | .deontic _ (.disj ..) => true | _ => false
  let it := objs.toList.flatMap (Core.conjTestsIn jr false)
  let roleChoices := objs.toList.filter fun o => match o with | .choiceOf .. => true | _ => false
  let rct := roleChoices.flatMap (Core.choiceOfIn res dk pl)
  let one : Verbalization.Obj → Bool := fun o => match o with
    | .disj _ _ [_] | .deontic _ (.disj _ _ [_]) => true
    | _ => false
  IO.println (s!"the core's membership tests: {fw.length} of rules whose consequent is declared asserted only, " ++
    s!"{sch.tests.length - fw.length - vt.length - rt.length - ct.length - dt.length - rct.length - it.length} " ++
    s!"of an equality's converse, {vt.length} of a value constraint, {rt.length} of a ring constraint, " ++
    s!"{ct.length} of a choice, {dt.length} of a disjunctive mandatory or a mandatory on one role, " ++
    s!"{rct.length} of the {roleChoices.length} choices over roles, {it.length} of facts said together as " ++
    "impossible, a ring test two sentences give counted once")
  mark "the core's membership tests"
  IO.println (s!"disjunctive mandatories read, each clause naming a role of its noun: " ++
    s!"{(disjs.filter (!one ·)).length}, and {(deonDisjs.filter (!one ·)).length} under a modality; " ++
    s!"mandatories on one role read as one such clause: {(disjs.filter one).length}, and " ++
    s!"{(deonDisjs.filter one).length} under a modality")
  if dump == some "disj" then
    for (s, o) in said do
      match o with
      | .disj e x as | .deontic _ (.disj e x as) =>
        IO.println s!"DISJ\t{s}\t{((Core.disjRoles res e x as).getD []).map (·.1)}"
      | _ => pure ()
  let pa := Core.playedAllIn (Core.roleTableAll sp nm objs.toList)
  let ik := Core.ftKeyIn nm Core.instReading
  let dsch := Core.deonticOfIn nm as dk pl pa ik jr objs.toList
  let obliged := objs.toList.flatMap Core.obliged
  let oneOb := fun (o : Verbalization.Obj) => Core.deonticOfIn nm as dk pl pa ik jr [.deontic .obligatory o]
  let gives := obliged.filter fun o => let d := oneOb o
    !(d.ucs.isEmpty && d.mcs.isEmpty && d.tests.isEmpty && d.xucs.isEmpty)
  let prohibited := objs.toList.filter fun o => match o with | .impossible true _ => true | _ => false
  let pt := objs.toList.flatMap (Core.conjTestsIn jr true)
  IO.println (s!"the deontic schema, of {obliged.length} obliged sentences, {gives.length} giving a constraint: " ++
    s!"{dsch.ucs.length} uniqueness, {dsch.xucs.length} external uniqueness, {dsch.mcs.length} mandatory, " ++
    s!"{dsch.tests.length} membership tests, {pt.length} of them of the {prohibited.length} prohibitions")
  mark "the deontic schema"
  if dump == some "impossible" then
    for (s, o) in said do
      match o with
      | .impossible d (a :: as) =>
        if (Core.conjTestsIn jr d o).isEmpty then
          let why := if !((a :: as).all Verbalization.unquantified) then "a role said more than one or the same"
            else match jr (Core.conjRule a as) with
              | none => "no join"
              | some (_, r) => if !Core.factLegs r then "a leg over an object type's population"
                else "a comparison reads a value no fact binds"
          IO.println s!"IMPOSSIBLE\t{if d then "forbidden" else "impossible"}\t{why}\t{s}"
      | _ => pure ()
  let clausesNamed : Verbalization.Obj → Bool := fun
    | .choice _ x cs => (Core.clauseFTs res x cs).isSome
    | _ => false
  let byHolds := fun (os : List Verbalization.Obj) =>
    let ks := os.map fun o => match o with
      | .choice .atMostOne .. => "at most one" | .choice .exactlyOne .. => "exactly one"
      | .choice .atLeastOne .. => "at least one" | _ => ""
    ks.eraseDups.map fun k => (k, (ks.filter (· == k)).length)
  IO.println (s!"choices whose every clause names a unary fact type of their noun: " ++
    s!"{byHolds (choices.filter clausesNamed)} of {choices.length}; the rest, a clause a subtype's or no declared " ++
    s!"unary reading: {byHolds (choices.filter (!clausesNamed ·))}")
  mark "choices"
  let ringKind : Verbalization.Ring → String := fun
    | .irreflexive => "irreflexive" | .asymmetric => "asymmetric" | .antisymmetric => "antisymmetric"
    | .symmetric => "symmetric" | .intransitive => "intransitive" | .transitive => "transitive"
    | .acyclic => "acyclic" | .reflexive => "reflexive"
  let tested := rings.filter fun o => !(Core.ringOfD nm as o).isEmpty
  let byKind := fun (os : List Verbalization.Obj) =>
    let ks := os.map fun o => match o with | .ring k _ => ringKind k | _ => ""
    ks.eraseDups.map fun k => (k, (ks.filter (· == k)).length)
  let kindTested := fun (o : Verbalization.Obj) => match o with | .ring k _ => Core.ringTested k | _ => false
  let untested := rings.filter fun o => (Core.ringOfD nm as o).isEmpty
  IO.println (s!"ring constraints testing a fact type: {tested.length} of {rings.length}; " ++
    s!"of a kind no join tests: {byKind (untested.filter (!kindTested ·))}; " ++
    s!"in a reading not binary of one noun or naming no fact type: {byKind (untested.filter kindTested)}")
  mark "ring constraints"
  let quants := objs.toList.filter fun o => match o with | .quantified .. => true | _ => false
  let unnamed : Verbalization.Obj → Bool := fun
    | .quantified _ a p adj b t => (res (Core.qReading a p adj b t)).isNone
    | _ => false
  IO.println (s!"quantified sentences naming a fact type: {(quants.filter (!unnamed ·)).length} of {quants.length} " ++
    s!"(the rest name a reading no fact type declares)")
  mark "quantified sentences"
  if dump == some "quantified" then
    for (s, o) in said do
      if unnamed o then IO.println s!"QUANT\t{s}"
  -- the For-each sentences: Halpin and Curland's uniqueness or mandatory over the roles said "that"
  let fes := said.toList.filterMap fun so => match so.2 with
    | .forEach _ _ a => some (so.1, a)
    | .deontic _ (.forEach _ _ a) => some (so.1, a)
    | _ => none
  let feNamed := fes.filter fun sa => (res sa.2.r).isSome
  let feBin := feNamed.filter fun sa => sa.2.ts.length == 2
  let external (a : Verbalization.Atom) : Bool := !(Core.xucOfIn res (.forEach [] [] a)).isEmpty
  let feExt := fes.filter fun sa => external sa.2
  IO.println (s!"For-each sentences naming a fact type: {feNamed.length} of {fes.length}, " ++
    s!"{feBin.length} binary and {feNamed.length - feBin.length} of more roles; " ++
    s!"{feExt.length} more an external uniqueness over binary fact types each names")
  mark "for-each sentences"
  if dump == some "foreach" then
    for (s, a) in fes do
      if (res a.r).isNone && !external a then IO.println s!"FOREACH\t{s}"
  if dump == some "xucs" then
    for x in sch.xucs do
      IO.println s!"XUC\t{x.head}\t{x.legs.map (·.ft)}"
  if dump == some "mcs" then
    let mut i := sch.ucs.length
    for m in sch.mcs do
      IO.println s!"MC\t{i}\t{m.2.1}\t{m.2.2}\t{m.1.length} roles counted"
      i := i + 1
  let fts := Id.run do
    let mut seen : Std.HashSet Verbalization.BReading := {}
    let mut out : Array (String × List Words) := #[]
    let mut i := 0
    for r in ds do
      if !seen.contains r then
        seen := seen.insert r
        out := out.push (Core.nameIn nm r i, Core.Join.nounsOf r)
      i := i + 1
    return out.toList
  let sps := Core.absorbPairs objs.toList
  let tops : Std.HashMap Words Words :=
    sps.foldl (fun m p => m.insert p.1 (Core.topIn sps sps.length p.1)) {}
  let top : Words → Words := fun n => tops.getD n n
  let U := sch.ucs
  let Mn := sch.mcs.map (·.2)
  let F := Core.functionalTopsIn U top fts
  let g := Core.halpinIn U Mn F top
  let tableOf : String × List Words → Core.Table := fun x =>
    match (g x.1 x.2).bind (x.2[·]?) with
    | some n => .object (top n)
    | none => .own x.1
  let objTabs := fts.filterMap fun x => match tableOf x with | .object t => some (t, x.2.length) | _ => none
  let tabs : Std.HashSet Words := objTabs.foldl (fun h p => h.insert p.1) {}
  let own := fts.filter fun x => match tableOf x with | .own _ => true | _ => false
  let keyed := own.filter fun x => (Core.ownKey U x.1 x.2.length).isSome
  let other : Words → String → Bool := fun n k => let t := top n; F.any fun p => p.1 == t && p.2 != k
  let oneOne := fts.filterMap fun x => match x.2 with
    | [a, b] => if U.contains (x.1, [0]) && U.contains (x.1, [1]) then some (x.1, a, b) else none
    | _ => none
  let cases := oneOne.map fun (k, a, b) =>
    let o0 := other a k
    let o1 := other b k
    if o0 != o1 then 0 else if !o0 then 2 else if Mn.contains (k, 0) != Mn.contains (k, 1) then 1 else 3
  let open_ := sps.map (·.1) |>.eraseDups |>.filter fun t => (sps.lookup (top t)).isSome
  let ets := Core.schemedTypesOf objs.toList
  let seps := (Core.subtypePairs objs.toList).map (·.1) |>.eraseDups |>.filter ets.contains
  IO.println (s!"Rmap, Halpin's default grouping of {fts.length} fact types: {objTabs.length} grouped into " ++
    s!"{tabs.size} object types' tables ({(objTabs.filter (·.2 == 1)).length} unary, " ++
    s!"{(objTabs.filter (·.2 == 2)).length} binary); {own.length} separate tables, {keyed.length} keyed by a " ++
    s!"uniqueness and {own.length - keyed.length} by all their roles")
  mark "Rmap"
  IO.println (s!"1:1 binaries: {oneOne.length}; on the side of the only one with another functional role " ++
    s!"{(cases.filter (· == 0)).length}, of the only mandatory role {(cases.filter (· == 1)).length}, the first " ++
    s!"role {(cases.filter (· == 3)).length}, a separate table {(cases.filter (· == 2)).length}")
  IO.println (s!"subtypes with a reference scheme of their own, each its own table: {seps.length}; " ++
    s!"absorbed subtypes whose chain does not end, in no top supertype's table: {open_.length}")
  -- the uniqueness constraints over fact types of three roles or more, against Halpin's rule that each spans all the
  -- roles of its fact type but at most one
  let ftm : Std.HashMap String (List Words) := fts.foldl (fun m x => m.insert x.1 x.2) {}
  let nary := U.eraseDups.filterMap fun u => (ftm.get? u.1).bind fun ns =>
    if 3 ≤ ns.length then some (u, ns) else none
  let short := nary.filter fun p => p.1.2.length + 1 < p.2.length
  IO.println (s!"uniqueness over fact types of three roles or more: {nary.length} over " ++
    s!"{(nary.map (·.1.1)).eraseDups.length} fact types, {short.length} spanning fewer than all their roles but one")
  mark "n-ary uniqueness"
  if dump == some "keys" then
    for (u, ns) in nary do
      IO.println s!"KEY\t{u.1}\t{u.2}\t{ns.map (" ".intercalate ·)}"
  if dump == some "rmap" then
    for x in fts do
      let t := match tableOf x with
        | .object n => s!"table of {" ".intercalate n}"
        | .own k => s!"own table {k}"
      IO.println s!"RMAP\t{x.1}\t{t}\t{x.2.map (" ".intercalate ·)}"
  if dump == some "rings" then
    for o in rings do
      match o with
      | .ring k r => IO.println s!"RING\t{ringKind k}\t{(Core.ringOfD nm as o).length}\t{" ".intercalate r.words}"
      | _ => pure ()
  let dis := ((vals.filter fun p => !Core.agreed vals p.1 p.2).map (·.1)).eraseDups
  IO.println s!"nouns whose value sentences list different values, their value constraints left out: {dis.length}"
  mark "value sentences"
  let vn := ((Core.valsAgreed vals).map (·.1)).eraseDups
  IO.println (s!"value constraints stating a relation and testing no role, their noun playing none: " ++
    s!"{(vn.filter fun n => (pl n).isEmpty).length}")
  if dump == some "values" then
    for n in dis do IO.println s!"VALUES\t{" ".intercalate n}"
  -- the rules as Core.rulesOf keeps them: keepStrat over the compiled rules, then posRules
  let unf := Core.unfixedIn dk
  let pr := Core.playedArIn (Core.roleTableAr sp nm objs.toList)
  let pre := objs.toList.flatMap (Core.ruleOfD nm as dk sp pr jr)
  let B := Core.mcPosOf sch.mcs
  let short := Core.shortOf unf (Core.failedIn nm as dk sp pr jr objs.toList ++ Core.dropHeads B pre) pre
  let K := pre.filter fun r => r.legs.all fun l => !l.neg || !unf.contains l.ft || !short.contains l.ft
  let strat := Core.stratB K
  let shortDenial : Core.Join.Leg → Bool := fun l => l.neg && unf.contains l.ft && (!strat || short.contains l.ft)
  let left := pre.filter fun r => r.legs.any shortDenial
  let keptD := (sch.rules.filter fun r => r.legs.any fun l => l.neg && unf.contains l.ft).length
  IO.println (s!"join rules denying a fact type a sentence declares derived: {keptD} kept, {left.length} left " ++
    s!"out for denying one the rules derive short of what the sentences say")
  mark "join rules denying"
  if !strat then
    IO.println "those rules would not be stratified: each denying a fact type a sentence declares derived is left out"
  IO.println s!"strata the rules are closed in: {(Core.strata sch.rules).length}"
  mark "strata"
  let aggSents := objs.toList.filter fun o => match o with | .agg .. => true | _ => false
  let aggHeads := sch.aggs.map (·.head)
  let denyAgg := sch.rules.filter fun r => r.legs.any fun l => l.neg && aggHeads.contains l.ft
  IO.println (s!"aggregates: {sch.aggs.length} of {aggSents.length} aggregate sentences, " ++
    s!"{(sch.aggs.filter (·.op == .count)).length} counts and {(sch.aggs.filter (·.op == .sum)).length} sums, " ++
    s!"{(sch.aggs.filter (·.nkey == 1)).length} grouped by one value; the rules and aggregates closed in " ++
    s!"{(Core.strata sch.lv).length} strata; {denyAgg.length} rules deny an aggregate's fact type")
  mark "aggregates"
  if dump == some "aggs" then
    let mB := Core.mcPosOf sch.mcs
    for (t, o) in said do
      match o with
      | .agg i c v f x ants =>
        let why := if !Core.derivedOnlyD nm as dk c.r then "consequent not declared derived only" else
          let n := Core.freshSub (c :: ants.map (·.2))
          let c' := Core.foldAtom c v n
          match jr (.drule i c' ants) with
          | none => "no join"
          | some (_, r) =>
            let atoms := c' :: ants.map (·.2)
            let al := Core.Join.linksIn sp atoms
            match Core.aggOfJ al (Core.Join.keysOf al atoms) c' (v.1, some n) f x ants r with
            | none =>
              let xk := (ants.map (·.2)).findSome? (Core.namedKey al x)
              s!"no aggregate over {r.head}: {if xk.isNone then "no antecedent role X names" else "unbound"}"
            | some a => if !Core.aggKeep mB a then s!"not kept: {a.head}"
              else if sch.aggs.any (fun b => b.head == a.head && b.nkey == a.nkey && b.pos == a.pos) then "kept"
              else "left out for its strata"
        IO.println s!"AGG\t{why}\t{t}"
      | _ => pure ()
  let kept := if strat then K else Core.keepFixed unf pre
  IO.println (s!"join rules left out for deriving no value at a position a mandatory constraint reads: " ++
    s!"{kept.length - sch.rules.length}")
  mark "join rules left out"
  if dump == some "unfixed" then
    for r in left do
      let denied := r.legs.filter shortDenial
      -- each denied fact type's shape: the rules that derive it, each as its said and denied legs' count
      let shapeOf (ft : String) : String :=
        match pre.filter (·.head == ft) with
        | [] => "declared"
        | rs => ",".intercalate (rs.map fun q =>
          s!"{(q.legs.filter (!·.neg)).length}+{(q.legs.filter (·.neg)).length}")
      IO.println (s!"UNFIXED\t{r.head}\t" ++ " | ".intercalate (denied.map fun l => s!"{l.ft} {shapeOf l.ft}"))
  if let some path ← IO.getEnv "CENSUS_EMIT" then
    -- the Status an instance stands in is the walk's (Core.Serve.walk), not the rules the metamodel says it by
    let cur := (Core.ftKeyIn nm ⟨Core.Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩).getD ""
    let passed := (Core.ftKeyIn nm ⟨Core.Join.instanceNoun, [(["has", "passed"], [], ["Transition"])], []⟩).getD ""
    let sch := { sch with rules := sch.rules.filter (·.head != cur) }
    let stamp (what : String) (n : Nat) : IO Unit := do
      if timed then IO.eprintln s!"{what}: {n} at {(← IO.monoMsNow) - t0} ms"
    stamp "the report" 0
    -- createWSpec computed with as many rounds as close each stratum in turn (Core.closeSpec_eq), not the candidates'
    -- count
    let mut C : List Core.Fact := []
    for Rk in Core.strata sch.rules do
      C := Core.closeN Rk 100000 C
      if !(Core.newSpec Rk C).isEmpty then throw (IO.userError "a stratum did not close in 100000 rounds")
    let spec : Core.Obj := if Core.validSpec sch C then .q [Core.popObj C, Core.T] else .q [Core.popObj [], Core.F]
    stamp "facts closed over none" C.length
    let x : Core.Obj := .q [Core.popObj [], Core.popObj []]
    let testDef (name verb : String) (arg want : Core.Obj) : String :=
      s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), A(\"{verb}\"), " ++
        s!"K({arg.lambda})), K({want.lambda}))));\n"
    -- the places the store keeps, each holding the positions the mandatory constraints read
    let places := Core.placesIn nm dk
    let P := Core.fitPlaces sch places
    IO.println s!"places: {places.length}, of which {places.length - P.length} lack a position a mandatory reads"
    stamp "places" P.length
    IO.FS.writeFile (path ++ ".places") ("".intercalate (P.map fun p => s!"{p.1}\t{p.2}\n"))
    -- the store's statements (Core.Sql): the create statement of each of the map's tables, one a line, and each fact
    -- type's read, put and drop statements in a table keyed by its name, which the store's forms look it up in
    -- an own table is named by its fact type, or by its reading where an objectification names its fact type as the
    -- object type's table is named
    let objNames : Std.HashSet String := (Core.Sql.objEnts top g fts).foldl (fun h e => h.insert e.1) {}
    let pascal : Std.HashMap String String := Id.run do
      let mut m : Std.HashMap String String := {}
      let mut seen : Std.HashSet Verbalization.BReading := {}
      let mut i := 0
      for r in ds do
        if !seen.contains r then
          seen := seen.insert r
          m := m.insert (Core.nameIn nm r i) (Core.pascalOf r)
        i := i + 1
      return m
    let own : String → String := fun k => if objNames.contains k then pascal.getD k k else k
    let ddl := Core.Sql.ddlIn top own g sch.ucs fts
    -- the facts the readings say, each read into the fact type its reading names
    -- named as the schema names them: over every declaration, an objectified fact type by its objectifying noun
    let asAll := Core.altsOf objs.toList
    -- the schema's own facts: each declared object type's Domain, the first its declarations are said in, and each
    -- declared subtype pair
    let declDom : List (Words × String) := Id.run do
      let mut seen : Std.HashSet Words := {}
      let mut out : Array (Words × String) := #[]
      for (s, o) in said do
        let ns : List Words := match o with
          | .entityType n _ => [n]
          | .valueType n => [n]
          | .subtype a _ => [a]
          | .exclusiveSubtypes subs _ => subs
          | _ => []
        for n in ns do
          if !seen.contains n then
            if let some d := fileDom.get? s then
              seen := seen.insert n
              out := out.push (n, d)
      return out.toList
    let belongsR : Verbalization.BReading := ⟨["Function"], [(["belongs", "to"], [], ["Domain"])], []⟩
    let subR : Verbalization.BReading := ⟨["Object", "Type"], [(["is", "subtype", "of"], [], ["Object", "Type"])], []⟩
    -- and each declared object type's Object Kind: 'value' where it or a supertype is declared a value type, else
    -- 'entity'
    let vts : Std.HashSet Words := objs.toList.foldl (fun h o => match o with | .valueType n => h.insert n | _ => h) {}
    let sups := Core.subtypePairs objs.toList
    let isValue : Words → Bool := fun n => Id.run do
      let mut seen : List Words := [n]
      let mut frontier : List Words := [n]
      for _ in [0:sups.length + 1] do
        if frontier.any vts.contains then return true
        let next := (frontier.flatMap fun x => sups.filterMap fun p => if p.1 == x then some p.2 else none).eraseDups
          |>.filter (!seen.contains ·)
        if next.isEmpty then break
        seen := seen ++ next
        frontier := next
      return false
    let declared : List Words := (objs.toList.flatMap fun o => match o with
      | .entityType n _ => [n] | .valueType n => [n] | .subtype a _ => [a]
      | .exclusiveSubtypes subs _ => subs | _ => []).eraseDups
    let kindR : Verbalization.BReading := ⟨["Object", "Type"], [(["is", "of"], [], ["Object", "Kind"])], []⟩
    let reflect : List Verbalization.Obj :=
      declDom.map (fun (n, d) => .fact belongsR [" ".intercalate n, d]) ++
        (Core.subtypePairs objs.toList).eraseDups.map (fun (a, b) => .fact subR [" ".intercalate a, " ".intercalate b])
        ++ declared.map fun n => .fact kindR [" ".intercalate n, if isValue n then "value" else "entity"]
    let reflRead := reflect.filterMap (Core.instanceOfIn nm asAll)
    IO.println s!"the schema's own facts: {reflect.length}, read: {reflRead.length}"
    -- each role an entity type plays filed under that type and each of its supertypes (Core.Serve.Filing), where the
    -- store holds the instance-of fact type
    let valueTypes : List Words := objs.toList.filterMap fun o => match o with | .valueType n => some n | _ => none
    let sps := Core.subtypePairs objs.toList
    let ancestors : Words → List Words := fun n => Id.run do
      let mut out : List Words := [n]
      let mut frontier : List Words := [n]
      for _ in [0:sps.length + 1] do
        let next := (frontier.flatMap fun x => sps.filterMap fun p => if p.1 == x then some p.2 else none).eraseDups
          |>.filter (!out.contains ·)
        if next.isEmpty then break
        out := out ++ next
        frontier := next
      return out
    let fl : Core.Serve.Filing := match ik with
      | some ikk =>
        if P.contains (ikk, 2) then
          fts.filterMap fun x =>
            if x.1 == ikk || !P.any (·.1 == x.1) then none
            else
              let rs := (x.2.mapIdx fun i n => (i, n)).filterMap fun (i, n) =>
                if valueTypes.contains n then none else some (i + 1, (ancestors n).map (" ".intercalate ·))
              if rs.isEmpty then none else some (x.1, rs)
        else []
      | none => []
    -- a fact said of a subtype in a reading a supertype's fact type declares is read into that fact type: a subtype's
    -- instance plays its supertype's roles, being an instance of the supertype
    let upRead : Verbalization.Obj → Option Core.Fact := fun o =>
      (Core.instanceOfIn nm asAll o).orElse fun _ => match o with
        | .fact r vs =>
          (Census.prodL ((r.head :: r.mids.map (·.2.2)).map ancestors)).findSome? fun ns => match ns with
            | h :: ms => Core.instanceOfIn nm asAll
                (.fact { r with head := h, mids := (r.mids.zip ms).map fun (m, n) => (m.1, m.2.1, n) } vs)
            | [] => none
        | _ => none
    -- the facts said, each value of the .env masked replaced by its text (unmaskEnv), but a value of an object type
    -- stored through a Function: that one stays masked, and the store takes it sealed (env:seal)
    let said00 := saidFacts.filterMap upRead ++ reflRead
    let sealedNs : List String := said00.filterMap fun f =>
      if f.1 == "ObjectTypeIsStoredThroughFunction" then f.2.head? else none
    let envB := envBytes
    let said0 := if envB.isEmpty then said00 else said00.map fun f =>
      let sealedAt : List Nat := match fts.find? (·.1 == f.1) with
        | some (_, ns) => (ns.mapIdx fun i n => (i, " ".intercalate n)).filterMap fun (i, n) =>
            if sealedNs.contains n then some i else none
        | none => []
      (f.1, f.2.mapIdx fun i v => if sealedAt.contains i then v else unmaskEnv envB v)
    -- the fact types the .env's facts are of, named and counted and never valued: a secret the .env states as a
    -- value of an object type not stored through a Function is stored as it is said
    if !envB.isEmpty then
      let envFts := (said00.filter fun f => f.2.any fun v => (v.splitOn "⟦env:").length > 1).map (·.1)
      IO.println s!"env: the facts it says are of {envFts.eraseDups.map fun k => s!"{k} ({envFts.count k})"}"
    -- each machine the facts said declare, as the walk takes it (Core.Serve.Machine): a Transition's trigger read as
    -- the fact type whose reading its Event Type names, at the role the machine's object type or a supertype plays
    let pairsOf (k : String) : List (String × String) := said0.filterMap fun f =>
      if f.1 == k then match f.2 with | [a, b] => some (a, b) | _ => none else none
    let firstOf (ps : List (String × String)) (a : String) : Option String := (ps.find? (·.1 == a)).map (·.2)
    let trIn := pairsOf "TransitionIsDefinedInStateMachineDefinition"
    let trFrom := pairsOf "TransitionIsFromStatus"
    let trTo := pairsOf "TransitionIsToStatus"
    let trTrig := pairsOf "TransitionIsTriggeredByEventType"
    let initialIn := pairsOf "StatusIsInitialInStateMachineDefinition"
    let trigOf (ty e : String) : Option (String × Nat) := do
      let ws := (e.splitOn " ").filter (· != "")
      let (_, k) ← nm.find? fun x => x.1.words == ws
      let ns ← fts.lookup k
      let tys := (ancestors ((ty.splitOn " ").filter (· != ""))).map (" ".intercalate ·)
      let i ← ns.findIdx? fun n => tys.contains (" ".intercalate n)
      return (k, i + 1)
    let mut unread : Nat := 0
    let mut ms : List Core.Serve.Machine := []
    if cur != "" && ik.isSome then
      for (smd, ty) in pairsOf "StateMachineDefinitionIsForObjectType" do
        if let some start := (initialIn.find? (·.2 == smd)).map (·.1) then
          let mut steps : List Core.Serve.Step := []
          for (tr, _) in trIn.filter (·.2 == smd) do
            match firstOf trFrom tr, firstOf trTo tr, (firstOf trTrig tr).bind (trigOf ty) with
            | some src, some dst, some (k, pos) => steps := steps ++ [{ tr, src, dst, k, pos }]
            | _, _, _ => unread := unread + 1
          ms := ms ++ [{ ty, start, steps := Core.Serve.order steps }]
    IO.println (s!"machines walked: {ms.length}, with {(ms.map (·.steps.length)).foldl (· + ·) 0} Transitions; " ++
      s!"Transitions whose source, target or trigger is not read: {unread}")
    let filed0 := said0 ++ Core.Serve.filed (ik.getD "") fl said0
    let saidRead := Id.run do
      let mut seen : Std.HashSet Core.Fact := {}
      let mut out : Array Core.Fact := #[]
      for f in filed0 ++ Core.Serve.walk (ik.getD "") cur ms filed0 passed do
        if !seen.contains f then
          seen := seen.insert f
          out := out.push f
      return out.toList
    IO.println s!"facts said, read: {said0.length}; with their filings: {saidRead.length}; filed roles: {fl.length}"
    -- the facts said as app:said answers them, a constant; but a value of the .env still masked is read and sealed by
    -- the host as the store takes it (env:seal), and the census never holds it
    let envAt (o n : Nat) : Core.Form :=
      .comp (.prim "env:seal") (.const (.q [.a (envFile.getD ""), .a (toString o), .a (toString n)]))
    let (sealedFs, plainFs) := saidRead.partition fun f => f.2.any fun v => (envRef v).isSome
    let saidForm : Core.Form := if sealedFs.isEmpty then .const (Core.popObj saidRead) else
      .comp (.prim "concat") (Core.listF [.const (Core.popObj plainFs), Core.listF (sealedFs.map fun f =>
        Core.listF (.const (.a f.1) :: f.2.map fun v => match envRef v with
          | some (o, n) => envAt o n
          | none => .const (.a v)))])
    if !sealedFs.isEmpty then IO.println s!"env: {sealedFs.length} facts said hold a value the store takes sealed"
    let ftNames : Std.HashSet String := fts.foldl (fun h x => h.insert x.1) {}
    let unplanned := (saidRead.map (·.1)).eraseDups.filter fun k => !ftNames.contains k
    if !unplanned.isEmpty then
      IO.println s!"facts said of fact types with no statements: {unplanned.length}, of them {unplanned.take 8}"
    IO.FS.writeFile (path ++ ".ddl") ("".intercalate (ddl.map (· ++ ";\n")))
    let planRows := Core.Sql.planRowsIn top own g fts
    let ix := (Core.keyedP (.q [.n 1, .q planRows])).getD (.q [])
    -- the verbs served (Core.Serve), over the fact types the store holds, each named in its plan row
    let held := planRows.filterMap fun r => match r with | .q (.a n :: _) => some n | _ => none
    -- where an entity plays its roles: each noun's names to its top type's, and each top type's roles
    let nouns := (fts.flatMap (·.2)).eraseDups
    let pl : Core.Serve.Plays := {
      tops := nouns.flatMap fun n => [(String.join n, String.join (top n)), (" ".intercalate n, String.join (top n))]
      roles := fts.flatMap fun x => x.2.mapIdx fun i n => (String.join (top n), x.1, i + 1) }
    -- how synthesize speaks and checks an entity: each fact type's reading as it is said, the deontic schema, and
    -- each obligation no constraint states, by the nouns it names
    let playerOf : String → Nat → String := fun ft k =>
      (((fts.find? (·.1 == ft)).bind (·.2[k]?)).map (" ".intercalate ·)).getD "object"
    let rd := Id.run do
      let mut seen : Std.HashSet Verbalization.BReading := {}
      let mut out : Array (String × String × List String × String × List String) := #[]
      let mut i := 0
      for r in ds do
        if !seen.contains r then
          seen := seen.insert r
          let u := r.unbind
          out := out.push (Core.nameIn nm r i, " ".intercalate u.head,
            u.mids.map (fun m => " ".intercalate (m.1 ++ m.2)), " ".intercalate u.tail,
            (Core.Join.nounsOf r).map (" ".intercalate ·))
        i := i + 1
      return out.toList
    let judged := said.toList.filterMap fun (s, o) =>
      let inn := Core.obliged o
      if !inn.isEmpty && inn.all (fun x => let d := oneOb x
          d.ucs.isEmpty && d.mcs.isEmpty && d.tests.isEmpty && d.xucs.isEmpty) then some s else none
    -- the nouns a sentence names, each the longest declared noun its words say at that place
    let nounSet : Std.HashSet (List String) := nouns.foldl (·.insert ·) {}
    let longest := nouns.foldl (fun m n => max m n.length) 0
    let named (s : String) : List String := Id.run do
      let ws := ((String.map (fun c => if ".,;:'\"()".contains c then ' ' else c) s).splitOn " ").filter (· ≠ "")
      let arr := ws.toArray
      let mut out : List String := []
      let mut skip := 0
      for i in [0:arr.size] do
        if skip > 0 then skip := skip - 1
        else
          match (List.range longest).reverse.findSome? (fun l =>
              let n := (arr.extract i (i + l + 1)).toList
              if n.length == l + 1 && nounSet.contains n then some n else none) with
          | some n => out := " ".intercalate n :: out; skip := n.length - 1
          | none => pure ()
      return out.reverse.eraseDups
    let ob := judged.flatMap fun s => (named s).map (·, s)
    let says : Core.Serve.Says :=
      { rd := rd, D := dsch, dns := (Core.Serve.vnames dsch playerOf).map ("deontic " ++ ·), ob := ob }
    IO.println s!"synthesize: {rd.length} readings, {judged.length} obligations only a judgment settles"
    let A : Core.Serve.App :=
      { S := sch, P := P, ns := Core.Serve.vnames sch playerOf, names := held,
        pl := pl, ik := ik.getD "", fl := fl, cur := cur,
        ms := ms, tabs := Core.Sql.tablesIn top own g sch.ucs fts,
        fts := fts.map fun x => (x.1, x.2.map fun n => " ".intercalate n), says := says, sealed := sealedNs, passed := passed }
    -- the Sources the readings declare, each read through its Connector (Core.Fed): a fact type a Function yields
    -- named by its role's id where that names one the store holds, else by its reading, each role by its position
    let rowsOf (k : String) : List (List String) := said0.filterMap fun f => if f.1 == k then some f.2 else none
    let valOf (k a : String) : Option String := firstOf (pairsOf k) a
    let ftOf (reading role : String) : Option String :=
      let pre := ".".intercalate (role.splitOn ".").dropLast
      if held.contains pre then some pre else do
        let ws := (reading.splitOn " ").filter (· != "")
        let (_, k) ← nm.find? fun x => x.1.words == ws
        if held.contains k then some k else none
    -- the connection a Function is read through: the Domain connecting to its Federation, keyed as the store keys the
    -- objectified connection (domain.federation), else a connection declared of that Federation; "" where none is
    let conns := (pairsOf "DomainConnectsToFederation").map fun (d, f) => (d ++ "." ++ f, f)
    let connIds := ((rowsOf "DomainConnectsToFederationHasSendMode") ++
      (rowsOf "DomainConnectsToFederationCarriesSecretReference")).filterMap (·.head?)
    let connOf (fed : String) : String :=
      if fed.isEmpty then "" else match conns.find? (·.2 == fed) with
        | some (c, _) => c
        | none => (connIds.find? (·.endsWith ("." ++ fed))).getD ""
    let mut unresolved : Nat := 0
    let mut specs : Array Core.Fed.Spec := #[]
    for (src, fn) in pairsOf "SourceUsesConnector" do
      if let some fetcher := valOf "ConnectorFetchesWithFetcher" fn then
        let fed := (valOf "FunctionIsBackedByFederation" fn).getD ""
        let base := (valOf "FederationHasURL" fed).getD ""
        let address := match valOf "FunctionHasCallbackURI" fn with
          | some u => if u.startsWith "http" then u
              else (if base.endsWith "/" && u.startsWith "/" then String.ofList base.toList.dropLast else base) ++ u
          | none => (valOf "SourceHasURL" src).getD base
        let ys := (rowsOf "FunctionYieldsFactTypeWithRoleFromJSONPath").filterMap fun r => match r with
          | [f, ft, role, path] => if f == fn then some (ft, role, path) else none
          | _ => none
        let named := ys.filterMap fun (ft, role, path) => do
          let n ← ftOf ft role
          let pos ← (role.splitOn ".").getLast?.bind String.toNat?
          some (n, pos, path)
        unresolved := unresolved + (ys.length - named.length)
        let yields := (named.map (·.1)).eraseDups.map fun n =>
          let arity := ((fts.find? (·.1 == n)).map (·.2.length)).getD 0
          (n, (List.range arity).map fun i => ((named.find? fun x => x.1 == n && x.2.1 == i + 1).map (·.2.2)).getD "")
        specs := specs.push {
          src, fn, fetcher, address, yields,
          registered := valOf "FunctionHasDefinitionOrigin" fetcher == some "registered",
          conn := connOf fed,
          method := (valOf "FunctionIsCalledWithHTTPMethod" fn).getD "GET",
          params := (rowsOf "FunctionHasQueryParameterWithParameterValue").filterMap fun r => match r with
            | [f, n, v] => if f == fn then some (n, v) else none
            | _ => none,
          headers := (rowsOf "FederationHasHeaderWithHeaderValue").filterMap fun r => match r with
            | [f, h, v] => if f == fed then some (h, v) else none
            | _ => none,
          body := valOf "FunctionSendsQueryText" fn,
          rows := (valOf "FunctionReadsRowsAtJSONPath" fn).getD "$",
          conds := (rowsOf "FunctionReadsRowsWhereJSONPathEqualsConditionValue").filterMap fun r => match r with
            | [f, p, v] => if f == fn then some (p, v) else none
            | _ => none,
          more := valOf "FunctionPagesWhileJSONPath" fn,
          pagesBy := valOf "FunctionPagesByQueryParameter" fn,
          pagesFrom := valOf "FunctionPagesFromJSONPath" fn,
          -- a fact type the store does not declare counts as holding, and the Source is read whatever holds
          needs := let ns := ((pairsOf "SourceIsReadWhileFactTypeHolds").filter (·.1 == src)).map fun x => ftOf x.2 ""
            if ns.any (·.isNone) then [] else ns.filterMap id,
          cred := match valOf "FederationAuthenticatesWithHeader" fed with
            | some h => [h, (valOf "FederationHasCredentialEncoding" fed).getD ""]
            | none => [] }
    let reads := specs.toList.map Core.Fed.compile
    let notRead := reads.flatMap fun r => r.unread.map (r.spec.src ++ ": " ++ ·)
    IO.println (s!"sync: {reads.length} Sources, {(reads.filter (·.spec.registered)).length} read through a " ++
      s!"registered Fetcher; {unresolved} yields of a fact type the store does not hold; not read: {notRead}")
    let served := Core.Serve.verbs A ++ if reads.isEmpty then [] else [("sync", Core.Fed.syncF reads held)]
    IO.println (s!"store: {ddl.length} tables, {planRows.length} fact types with statements, names apart: " ++
      s!"{Core.Sql.apartIn top own g fts}")
    stamp "the store's statements" planRows.length
    if !Core.Sql.apartIn top own g fts then
      let es := Core.Sql.objEnts top g fts
      let owns := Core.Sql.ownFts g fts
      let ons := owns.map fun x => own x.1
      for n in ons.eraseDups do
        if (ons.filter (· == n)).length > 1 then IO.println s!"APART\town table named twice\t{n}"
      let names := fts.map (·.1)
      for n in names.eraseDups do
        if (names.filter (· == n)).length > 1 then IO.println s!"APART\tfact type named twice\t{n}"
      for x in owns do
        if (es.map (·.1)).contains (own x.1) then IO.println s!"APART\town table named as an object type's\t{x.1}"
        let cs := (List.range x.2.length).map (Core.Sql.ownCol x.2)
        if cs.eraseDups.length != cs.length then IO.println s!"APART\tcolumns named twice\t{x.1}\t{cs}"
      for e in es do
        if e.1 == e.2 then IO.println s!"APART\tcolumn named as its table's key\t{e.1}"
    -- the local create's test input: one fact of the first rule's first said leg that fits a place, over an empty
    -- store; and one of a fact type with no place, refused over an empty store and over one that holds it
    let leg? := (sch.rules.flatMap (·.legs)).find? fun l => !l.neg && P.contains (l.ft, l.args.length)
    let I : List Core.Fact := match leg? with
      | some l => [(l.ft, (List.range l.args.length).map fun i => s!"v{i}")]
      | none => []
    let F := I.map (·.1)
    -- the table the local create's test reads: the fact types the input's write loads, each empty
    -- the fact types each fact type's write loads, computed once: rdU and readsF are its lookups and its form
    let rdT := Core.rdTable sch
    stamp "the reads of each fact type" rdT.length
    let rdF := F ++ F.flatMap (Core.look rdT)
    let L : Core.Tbl := rdF.eraseDups.map fun ft => (ft, [])
    let U : List Core.Fact := [("no place", ["v0"])]
    -- each DEF's text in turn, the time at which it is written printed where CENSUS_TIME asks
    stamp "the reads of the test's input" L.length
    -- the app's DEFs, each form they repeat of at least CENSUS_SHARE values (48 where it is unset) written once as a
    -- DEF of its own and called by name where it recurs (Core.Share): the forms counted over all of them, then each DEF
    -- written with its forms named; CENSUS_SHARE=0 writes each DEF whole
    let verbDefs : List (String × (Unit → V)) := served.map fun v => ("verb:" ++ v.1, fun _ => v.2.toV)
    let mk0 : List (String × (Unit → V)) := [
        ("app:create", fun _ => Core.createWV sch),
        ("app:create_local", fun _ => Core.placedTV P sch),
        ("app:close", fun _ => Core.closeStrataV (Core.strata sch.rules)),
        ("app:reads", fun _ => (Core.tblReadsF rdT).toV),
        ("app:judge", fun _ => Core.placedJV P sch),
        ("app:model", fun _ => Core.closeStrataAV (Core.strataA sch)),
        ("app:read_sql", fun _ => (Core.Sql.readSqlF ix).toV),
        ("app:put_steps", fun _ => (Core.Sql.putStepsF ix).toV),
        ("app:drop_steps", fun _ => (Core.Sql.dropStepsF ix).toV),
        ("app:read", fun _ => (Core.Sql.readF ix).toV),
        ("app:load", fun _ => (Core.Sql.loadF ix).toV),
        ("app:create_db", fun _ => (Core.Sql.createF ix).toV),
        ("app:query", fun _ => (Core.Ask.queryF ix).toV),
        ("app:tools", fun _ => (Core.Serve.toolsF (served.map (·.1))).toV),
        ("app:init_db", fun _ => (Core.Sql.initF ddl).toV),
        ("app:said", fun _ => saidForm.toV),
        ("app:prompts", fun _ => (Core.Form.const (Core.Serve.promptsOf saidRead)).toV),
        ("app:skills", fun _ => (Core.Form.const (Core.Serve.skillsOf saidRead)).toV),
        ("app:init", fun _ => (Core.Form.comp (.prim "app:init_db")
          (.pair (.prim "id") (.comp (Core.Serve.fileF A.ik A.fl) (.comp (.prim "app:model")
            (.prim "app:said"))))).toV)]
    let mk := mk0 ++ verbDefs ++ Core.Serve.routeDefs.map fun (n, f) => (n, fun _ => f.toV)
    -- each form built in turn, its values counted where CENSUS_TIME asks
    let mut apps : List (String × V) := []
    for (name, f) in mk do
      let v := f ()
      if timed then stamp s!"{name} built" (Core.hashV v).2
      apps := apps ++ [(name, v)]
    let th := match (← IO.getEnv "CENSUS_SHARE").bind String.toNat? with
      | some 0 => 1000000000000
      | some n => n
      | none => 48
    let counts := apps.foldl (fun m p => (Core.countV th false m p.2).1) {}
    stamp "forms counted" counts.size
    let h ← IO.FS.Handle.mk path .write
    let mut bytes := 0
    let mut st : Core.Sharing := { counts }
    for (name, v) in apps do
      let n0 := st.defs.size
      let (st', v', _, _) := Core.shareV th false st v
      st := st'
      for (nm, body) in st.defs.extract n0 st.defs.size do
        let t := s!"DEF(\"{nm}\",\n    {Core.vLambda body});\n"
        bytes := bytes + t.length
        h.putStr t
      let t := s!"DEF(\"{name}\",\n    {Core.vLambda v'});\n"
      bytes := bytes + t.length
      stamp name t.length
      h.putStr t
    stamp "forms named" st.defs.size
    -- each test's text written as soon as it is made, so no more than one is held at a time
    for (what, text) in [
        ("test:app_create_empty", fun (_ : Unit) => testDef "test:app_create_empty" "app:create" x spec),
        ("app:cnames", fun _ => s!"DEF(\"app:cnames\",\n    K({(Core.atoms (cnames sch)).lambda}));\n"),
        ("test:app_create_local", fun _ =>
          testDef "test:app_create_local" "app:create_local" (Core.stT L I) (Core.placedTSpec P sch L I)),
        ("test:app_create_unplaced", fun _ =>
          testDef "test:app_create_unplaced" "app:create_local" (Core.stT [] U) (Core.placedTSpec P sch [] U)),
        ("test:app_create_held", fun _ => testDef "test:app_create_held" "app:create_local"
          (Core.stT [("no place", [["v0"]])] U) (Core.placedTSpec P sch [("no place", [["v0"]])] U)),
        ("test:app_close", fun _ =>
          testDef "test:app_close" "app:close" (Core.popObj I) (Core.popObj (Core.stratSpec sch.rules I))),
        ("test:app_reads", fun _ =>
          testDef "test:app_reads" "app:reads" (Core.popObj I) (Core.atoms rdF)),
        ("test:app_judge", fun _ =>
          testDef "test:app_judge" "app:judge" (Core.stT L I) (Core.placedJSpec P sch L I)),
        ("test:app_judge_unplaced", fun _ =>
          testDef "test:app_judge_unplaced" "app:judge" (Core.stT [] U) (Core.placedJSpec P sch [] U)),
        ("test:app_model", fun _ =>
          testDef "test:app_model" "app:model" (Core.popObj I) (Core.popObj (Core.modelSpec sch I)))] do
      let t := text ()
      bytes := bytes + t.length
      stamp what t.length
      h.putStr t
    h.flush
    IO.println (s!"wrote app:create, app:create_local, app:close, app:reads, app:judge " ++
      s!"({(Core.killPairs (Core.rulesA sch)).length} denied legs checked, " ++
      s!"{(Core.aggReads sch).eraseDups.length} fact types counts read) and app:model, " ++
      s!"{st.defs.size} forms they repeat named, {bytes} bytes, to {path}")
    let sizes := (rdT.map fun p => (p.2.eraseDups).length).toArray.qsort (· < ·)
    let pct (q : Nat) : Nat := sizes[(sizes.size * q / 100).min (sizes.size - 1)]?.getD 0
    IO.println (s!"fact types a write of one fact type loads, over {sizes.size}: median {pct 50}, p90 {pct 90}, " ++
      s!"max {sizes.back?.getD 0}")
    IO.println s!"rules that say no leg: {(sch.rules.filter fun r => !r.legs.any (!·.neg)).length}"
  if dump == some "heads" then
    for o in drs do
      match o with
      | .drule _ c _ => if (jr o).isSome then
          IO.println s!"HEAD\t{Core.derivedD nm as dk c.r}\t{Core.derivedOnlyD nm as dk c.r}\t{c.r.words}"
      | _ => pure ()
  if dump == some "joins" then
    for (s, o) in said do
      match o with
      | .drule _ c as =>
        if (jr o).isNone then
          let miss := (c :: as.map (·.2)).filter fun a =>
            (Core.Join.subAtomIn sp a).isNone && (res a.r).isNone
          IO.println s!"JOIN\t{s}\t[{" | ".intercalate (miss.map fun a => " ".intercalate a.r.words)}]"
      | .jrule _ cs as =>
        if (Core.Join.jsubOfIn sp res o).isEmpty then
          let miss := (cs ++ as.map (·.2)).filter fun a =>
            (Core.Join.subAtomIn sp a).isNone && (res a.r).isNone && (Core.Join.cmpAtomIn sp res a).isNone
          IO.println s!"JSUB\t{s}\t[{" | ".intercalate (miss.map fun a => " ".intercalate a.r.words)}]"
      | _ => pure ()
  IO.println s!"bound rules as joins: {js.length} of {drs.length} (the rest name a reading no fact type declares); {jok.length} said and safe, {neg.length} with a denied leg, {(js.filter (·.1)).length} iff"
  let text := js.map fun p => (Core.JoinForm.compileJR p.2).lambda
  IO.println s!"emitted as forms: {js.length}, {(js.filter fun p => !p.2.cmps.isEmpty).length} of them comparing values, {text.foldl (· + ·.length) 0} bytes of lambda"
  if dump == some "lambda" then
    for p in js, t in text do IO.println s!"LAMBDA\t{p.2.head}\t{t}"
  for s in dumped do IO.println s!"DUMP	{s}"
  return 0
