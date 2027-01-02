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
(Binding): `App has navigable Domain` reads `App has navigable- Domain`.

  lake exe readings-census <dir or file>...
  CENSUS_DUMP=<shape> ...         also prints each refused sentence of that shape, as a DUMP line
  CENSUS_DUMP=all ...             also prints every refused sentence
  CENSUS_DUMP=nothing ...         also names each sentence of the metamodel that holds less than it says, as those of the
                                  package itself always are (Core.Contribution)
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
                                  derived that what is kept derives short of what the sentences say (Core.shortWith):
                                  its consequent's fact type, then each such denied fact type with the rules
                                  that derive it, each as its said and denied legs' count ("declared" where no rule
                                  derives it), as an UNFIXED line; and each fact type derived short for a sentence of
                                  its own, as a SHORT line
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
  CENSUS_DUMP=literals ...        also prints each rule, or facts said together, read with a comparison with a literal
                                  in full (Core.compared), as a DUMP line
  CENSUS_DUMP=restricted ...      also prints each restricted constraint read, with the reading of each of its atoms, as
                                  a DUMP line
  CENSUS_DUMP=relative ...        also prints each rule, or facts said together, read with each relative clause a fact
                                  of its own (Verbalization.relative), with the reading of each of its atoms, as a DUMP
                                  line
  CENSUS_DUMP=infull ...          also prints the readings of each sentence with a clause read in full
                                  (Core.InFull.raise), as they are said and as they are read, as a DUMP line
  CENSUS_EMIT=<file> ...          also writes the app's DEFs: its verbs, what a host asks beside them
                                  (Core.Publication.operations, controls), and each form they repeat
  CENSUS_BEFORE=<file> ...        with CENSUS_EMIT, names the DEFs of the compile before, beside which it left what it
                                  said (<file>.said) and its statements (<file>.ddl); the declarations it said keep
                                  their ordinals (Core.Bootstrap.placed); and writes the change from that
                                  compile's store to this one's (Core.Serve.Install) as the DEF app:install, beside the
                                  DEFs (<emitted>.install), or says why the store is built from the start; where this
                                  compile would read what that one read, by the same compiler, and the DEFs named are
                                  those that one wrote, it writes nothing and ends with 3
  CENSUS_SCHEMA=<file> ...        writes the relational schema of the last package or folder named, and not of the
                                  packages beside it, as the statements of the SQL dialect CENSUS_DIALECT names
                                  (Core.TableView), with what the tables do not hold, and ends
  CENSUS_LEAN=<file> ...          writes the readings of the packages named as a Lean module (Core.ToLean), one predicate
                                  a fact type and one constructor a rule, with what the module leaves out, and ends
  CENSUS_SHARE=<n> ...            with CENSUS_EMIT, writes each form that is left with n values or more, its own forms
                                  so written, as a DEF of its own, named by what it says and called by name wherever
                                  it stands (Core.Share), 32 where it is unset; 0 writes each DEF whole
  CENSUS_TIME=1 ...               also prints, to stderr, the time taken to parse and to compile the schema, the
                                  time at which each part of the report is printed, and with CENSUS_EMIT the time at
                                  which the DEFs are formed and written

The schema is computed by Core.schemaOfFast, proved the same as Core.schemaOf. The relational map is Halpin's default
grouping, Core.halpinIn over the schema's uniqueness and mandatory constraints, within the columns a table has
(Core.place): where absorbing would make a table wider, its widest subtypes get tables of their own. Each fact type is
listed once, and the top of a noun's chain of absorbing subtype pairs is computed once for each subtype.
-/
import LambdaHost.Core.Unknown
import LambdaHost.Core.Readings
import LambdaHost.Core.Emit
import LambdaHost.Core.Rmap
import LambdaHost.Core.Local
import LambdaHost.Core.Judge
import LambdaHost.Core.Csdp
import LambdaHost.Core.Exact
import LambdaHost.Core.Served
import LambdaHost.Core.SqliteDriver
import LambdaHost.Core.Sql
import LambdaHost.Core.Ask
import LambdaHost.Core.Serve
import LambdaHost.Core.Filing
import LambdaHost.Core.ReplayInputs
import LambdaHost.Core.WalkImpact
import LambdaHost.Core.Resource
import LambdaHost.Core.Commands
import LambdaHost.Core.Crud
import LambdaHost.Core.NavIndexes
import LambdaHost.Core.Install
import LambdaHost.Core.Kept
import LambdaHost.Core.Loose
import LambdaHost.Core.Worded
import LambdaHost.Core.Frames
import LambdaHost.Core.PaneProgram
import LambdaHost.Core.WatchPlan
import LambdaHost.Core.VisibilityProof
import LambdaHost.Core.RoleVerbalization
import LambdaHost.Core.Fed
import LambdaHost.Core.CallBody
import LambdaHost.Core.CallEffects
import LambdaHost.Core.LiteralComparison
import LambdaHost.Core.Rest
import LambdaHost.Core.Peer
import LambdaHost.Core.Contribution
import LambdaHost.Core.Apart
import LambdaHost.Core.InFull
import LambdaHost.Core.Cycles
import LambdaHost.Core.Counts
import LambdaHost.Core.Question
import LambdaHost.Core.Bounds
import LambdaHost.Core.Until
import LambdaHost.Core.Adjective
import LambdaHost.Core.Sequences
import LambdaHost.Core.Zeros
import LambdaHost.Core.Stated
import LambdaHost.Core.Tested
import LambdaHost.Core.Named
import LambdaHost.Core.Denied
import LambdaHost.Core.Wording
import LambdaHost.Core.Assumption
import LambdaHost.Core.Audit
import LambdaHost.Core.Bootstrap
import LambdaHost.Core.TableView
import LambdaHost.Core.DomainMeaning
import LambdaHost.Core.ProgramReadings
import LambdaHost.Core.Publication
import LambdaHost.Core.SubjectReads
import LambdaHost.Core.Answering
import LambdaHost.Core.Abduction
import LambdaHost.Core.KernelSeed
import LambdaHost.Core.KernelClosure
import LambdaHost.Core.Falsity
import LambdaHost.Core.ToLean
import LambdaHost.Core.Vocabulary
import LambdaHost.Core.Pieces
import LambdaHost.Core.Spoken
import LambdaHost.Core.Unbounded
import Lean.Data.Json
import Lean.CompactedRegion
import LambdaHost.Core.Subjects
import LambdaHost.Core.FoldClauses
import LambdaHost.Core.Migration
open Verbalization


namespace Census

/-- An item of a sentence as it is written. -/
abbrev Raw := Core.Wording.Item

def punct : List Char := [',', ';', ':', '{', '}', '“', '”']

/-- The lexer and the sentence splitter agree on what may follow a closing quote. -/
private def endsLiteralAfterQuote (d : Char) : Bool :=
  d.isWhitespace || punct.contains d || d == '.' || d == ')'

/-- A literal closes at a quote that ends a word. An internal apostrophe stays, and a doubled apostrophe is always an
apostrophe, whatever follows it: `'Maslow''s hierarchy'`, `'where kind = ''x'' and n > 3'`. A literal that ends in an
apostrophe says it doubled before the quote that closes it. -/
def litEnd (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '\'' :: '\'' :: rest => litEnd ('\'' :: acc) rest
  | '\'' :: rest =>
    match rest with
    | [] => (acc.reverse, [])
    | d :: _ => if endsLiteralAfterQuote d then (acc.reverse, rest)
      else litEnd ('\'' :: acc) rest
  | c :: rest => litEnd (c :: acc) rest

/-- A word's rest after the character prev, and what follows it: it ends at a space, an opening parenthesis, a quote or
a punctuation mark, save a colon or an apostrophe between two letters, which stays in the word, as lambda's names keep a
colon (`schema:Thing`) and a possessive its apostrophe (`a Customer's Order`). A period before a space ends the word
too, where two sentences are read as one (joined). -/
def wordEnd (prev : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | d :: rest =>
    let inner := (d == ':' || d == '\'') && prev.isAlpha && match rest with | e :: _ => e.isAlpha | [] => false
    let ends := d == '.' && (rest.head?.map Char.isWhitespace).getD false
    if d.isWhitespace || d == '(' || ends || ((d == '\'' || punct.contains d) && !inner) then ([], d :: rest)
    else let (v, r) := wordEnd d rest; (d :: v, r)

/-- A reference mode written against its object type with no dot, a unit (`Weight(kg:)`) or a value type (`Site(URL)`), and
what follows it (Halpin 2001, section 3.4). -/
def modeAgainst (w : List Char) : List Char → Option (String × List Char)
  | '(' :: cs =>
    let (m, rest) := cs.span (· != ')')
    let name := if m.getLast? == some ':' then m.dropLast else m
    if (w.head?.map Char.isUpper).getD false && !name.isEmpty && !rest.isEmpty &&
        name.all fun c => c.isAlpha || "%#$€£°".toList.contains c
    then some (String.ofList m, rest.drop 1) else none
  | _ => none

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
    else if punct.contains c || (c == '.' && (cs.head?.map Char.isWhitespace).getD false) then .p c :: rawLex cs
    else
      let (v, rest) := wordEnd c cs
      let w := c :: v
      if w.getLast? == some '-' && w.any (· != '-') then
        .w (String.ofList w.dropLast) :: .w "-" :: rawLex rest
      else match modeAgainst w rest with
        | some (m, rest) => .w (String.ofList w) :: .ref m :: rawLex rest
        | none => .w (String.ofList w) :: rawLex rest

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

/-- Whether a clause opens here: a noun, bare or after a quantifier or a hyphen-bound adjective, or a denial. A rule's
"and" before any other word is a word of a predicate's (`determines purposes and means of`). -/
def opensClause (rs : List Raw) : Bool :=
  capNext rs || match rs with
  | .w a :: r =>
    ["that", "some", "each"].contains (low a) || (["no", "a", "an", "any"].contains (low a) && capNext r) ||
      match r with
      | .w b :: _ => [("it", "is"), ("at", "most"), ("at", "least"), ("exactly", "one"), ("more", "than"), ("the", "same"),
          ("for", "each")].contains (low a, low b)
      | _ => false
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
    (["is", "the", "average", "of"], .aggOf .avg),
    (["is", "the", "max", "of"], .aggOf .max), (["is", "the", "min", "of"], .aggOf .min),
    (["then", "that"], .thenThat),
    (["at", "most", "one"], .quant .atMostOne), (["exactly", "one"], .quant .exactlyOne),
    (["at", "least", "one"], .quant .atLeastOne) ]

/-- The keyword phrases by their first word, those of one word in their order. -/
def phrasesBy : Std.HashMap String (List (List String × Kw)) :=
  phrases.foldr (fun p m => match p.1 with
    | [] => m
    | w :: ws => m.insert w ((ws, p.2) :: m.getD w [])) {}

/-- What says that a clause is known to be false, or not known to be: the clause is read over the fact type declared to
negate its own (Core.Falsity), so the first is a fact or a leg of that one, and the second denies one. -/
def falsity (rs : List Raw) : Option (List Tok × List Raw) :=
  match opensWith ["it", "is", "known", "to", "be", "false", "that"] rs with
  | some r => some ([.word Core.Falsity.mark], r)
  | none => (opensWith ["it", "is", "not", "known", "to", "be", "false", "that"] rs).map
      ([.kw .notTrue, .word Core.Falsity.mark], ·)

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

/-- Whether a double quote opens the next raw item. -/
def opensQuote : List Raw → Bool
  | .p '“' :: _ => true
  | .w t :: _ => t.toList.head? == some '"'
  | _ => false

/-- The raw items with the double quote that opens the first taken off. -/
def unquote : List Raw → List Raw
  | .p '“' :: rest => rest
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
  | .ref s :: rest => .ref (if s.endsWith ":" then (s.dropEnd 1).toString else s) :: toks { st with start := false, opened := false, clause := false } rest
  | .p ',' :: rest => .kw .comma :: toks { st with start := false, opened := false, clause := false } rest
  | .p ';' :: rest => .kw .semi :: toks { st with start := false, opened := false, clause := false } rest
  | .p '{' :: rest => .kw .lbrace :: toks { st with start := false, opened := false, clause := false } rest
  | .p '}' :: rest => .kw .rbrace :: toks { st with start := false, opened := false, clause := false } rest
  | .p '”' :: rest =>
    if st.quoting then .kw .endQuote :: toks { st with start := false, opened := false, clause := false, quoting := false } rest
    else toks st rest
  | .p _ :: rest => toks st rest
  | rs@(.w s :: rest) =>
    let st' := { st with start := false, opened := false, clause := false }
    -- "at least n and at most m", "at most n", "at least n" and "exactly n", after which NORMA may say "instances of"
    let counted := fun (q : Quant) (r : List Raw) => .kw (.quant q) :: toks st' ((opensWith ["instances", "of"] r).getD r)
    match opensWith ["at", "least"] rs with
    | some (n :: r1) =>
      match num? n, opensWith ["and", "at", "most"] r1 with
      | some a, some (m :: r2) =>
        match num? m with
        | some b => counted (.between a b) r2
        | none => fallback st st' s rest rs
      | some a, _ => if a != 1 then counted (.atLeast a) r1 else fallback st st' s rest rs
      | none, _ => fallback st st' s rest rs
    | _ =>
      match opensWith ["at", "most"] rs with
      | some (n :: r1) =>
        match num? n with
        | some a => if a != 1 then counted (.atMost a) r1 else fallback st st' s rest rs
        | none => fallback st st' s rest rs
      | _ =>
        match opensWith ["exactly"] rs with
        | some (n :: r1) =>
          match num? n with
          | some a => if a != 1 then counted (.between a a) r1 else fallback st st' s rest rs
          | none => fallback st st' s rest rs
        | _ => fallback st st' s rest rs
where
  fallback (st st' : St) (s : String) (rest : List Raw) (rs : List Raw) : List Tok :=
    if let some (ts, r) := falsity rs then ts ++ toks st' r else
    let l := low s
    match (phrasesBy.getD l []).find? (fun p => match saysWords p.1 rest with | some r => phraseOK p.2 r | none => false) with
    | some (ps, k) =>
      let r := (saysWords ps rest).getD []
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
      else if (s == "and" || s == "where") && st.ruled && opensClause rest then
        .kw .andKw :: toks { st' with clause := true } rest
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
The For-list is words and commas. A prohibition stays where it is said: that something is forbidden of each Person is not
that it is forbidden of all of them together. -/
def modalFirst (ts : List Tok) : List Tok :=
  match ts with
  | .kw .forEach :: rest =>
    match split rest [] with
    | some (_, .forbidden, _) | none => ts
    | some (pre, d, post) => .kw (.deon d) :: .kw .forEach :: pre ++ .kw .comma :: post
  | _ => ts
where
  /-- The For-list's tokens before the comma the modality follows, the modality, and the tokens after it. -/
  split : List Tok → List Tok → Option (List Tok × Deon × List Tok)
    | .kw .comma :: .kw (.deon d) :: post, acc => some (acc.reverse, d, post)
    | .word w :: r, acc => split r (.word w :: acc)
    | .sub n :: r, acc => split r (.sub n :: acc)
    | .kw .comma :: r, acc => split r (.kw .comma :: acc)
    | _, _ => none

/-- A sentence's tokens. -/
def tokens (raw : List Raw) : List Tok := modalFirst (toks { ruled := saysIf raw } raw)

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

/-- Keep both glyphs in the original sentence until the storage choice has
been recorded. The grammar needs only the assertion and derivation marks. -/
def semiBase (s : String) : String :=
  let drop := fun n => String.ofList (s.toList.take (s.length - n))
  if s.endsWith " **" then drop 1
  else if s.endsWith " ++" then drop 3
  else if s.endsWith semiMark then drop semiMark.length else s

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
def primaryOf (ds : Std.HashSet Verbalization.BReading) (as : List (Verbalization.BReading × Verbalization.BReading))
    (c : Verbalization.BReading) : Option Verbalization.BReading :=
  if ds.contains c then some c
  else (as.find? fun pa => pa.2 == c && ds.contains pa.1 && (Core.Join.permOf pa.1 pa.2).isSome).map (·.1)

/-- A declaration read where a rule marks the fact type fully derived: a sentence declaring one of those fact types
asserted declares it derived. -/
def fullyDerived (fs : Std.HashSet Verbalization.BReading) : Obj → Obj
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
  if t.endsWith ". **" then cut "**" ++ " **."
  else if t.endsWith ". *" then cut "*" ++ " *."
  else if t.endsWith ". ++" then cut "++" ++ " ++."
  else if t.endsWith ". +" then cut "+" ++ semiMark ++ "."
  else t

/-- A derivation mark written against the word it opens, as NORMA writes it (`*Each Woman is …`), set apart from it. -/
def markApart (t : String) : String :=
  let m := t.toList.takeWhile fun c => c == '*' || c == '+'
  let rest := t.toList.drop m.length
  if ["*", "**", "+", "++"].contains (String.ofList m) && (rest.head?.map Char.isUpper).getD false && !rest.contains '*'
  then String.ofList m ++ " " ++ String.ofList rest else t

/-- The sentences so far with one more: `Context: …` and the sentence `In this context, …` after it are one. -/
def joined (out : Array String) (s : String) : Array String :=
  match out.back? with
  | some c => if c.startsWith "Context:" && s.startsWith "In this context" then out.pop.push (c ++ ". " ++ s) else out.push s
  | none => out.push s

/-- The sentences of a markdown file: its prose outside code fences, headings, tables and comments, joined by
paragraph and split where a period ends a sentence outside a quoted literal. -/
def sentences (text0 : String) : List String := Id.run do
  let text := stripComments text0
  let mut paras : Array String := #[]
  let mut cur := ""
  let mut fence := false
  for line in text.splitOn "\n" do
    let t := derivedMark (markApart (trimS line))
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
      -- a doubled apostrophe in a literal is an apostrophe, as litEnd reads it, and neither closes the literal
      if c == '\'' && quoted && i + 1 < arr.size && arr[i + 1]! == '\'' then
        s := '\'' :: '\'' :: s
        prev := c
        i := i + 2
        continue
      if c == '\'' then
        if quoted then quoted := i + 1 < arr.size && !endsLiteralAfterQuote arr[i + 1]!
        else quoted := !prev.isAlphanum
      if c == '.' && !quoted && (i + 1 == arr.size || arr[i + 1]!.isWhitespace) then
        let sent := trimS (String.ofList s.reverse)
        if !sent.isEmpty then out := joined out sent
        s := []
      else
        s := c :: s
      prev := c
      i := i + 1
    let sent := trimS (String.ofList s.reverse)
    if !sent.isEmpty then out := joined out sent
  return out.toList

#guard sentences "A 'x' has B 'The answer's rows. More text.'. C 'y' holds." ==
  ["A 'x' has B 'The answer's rows. More text.'", "C 'y' holds"]
#guard sentences "A 'x' has B 'Maslow''s hierarchy. More text.'. C 'y' holds." ==
  ["A 'x' has B 'Maslow''s hierarchy. More text.'", "C 'y' holds"]
#guard litEnd [] "Maslow''s hierarchy'.".toList == ("Maslow's hierarchy".toList, ".".toList)
#guard sentences "A 'x' has B 'where k = ''x'' and n > 3. More.'. C 'y' holds." ==
  ["A 'x' has B 'where k = ''x'' and n > 3. More.'", "C 'y' holds"]
#guard sentences "A 'x' has B 'f(''a'', ''b''). It''s ''c''.'. A 'x' has B ''. A 'x' has B 'the dealers'''. C holds." ==
  ["A 'x' has B 'f(''a'', ''b''). It''s ''c''.'", "A 'x' has B ''", "A 'x' has B 'the dealers'''", "C holds"]
#guard litEnd [] "k = ''x'' and n > 3'.".toList == ("k = 'x' and n > 3".toList, ".".toList)
#guard litEnd [] "f(''a'', ''b'')', 'c'".toList == ("f('a', 'b')".toList, ", 'c'".toList)
#guard litEnd [] "the dealers'''.".toList == ("the dealers'".toList, ".".toList)
#guard litEnd [] "'.".toList == ([], ".".toList)
#guard litEnd [] "the dealers' price'.".toList == ("the dealers".toList, " price'.".toList)

/-- Raw items without the marks they open with, a derivation mark's or a list item's, and the derivation mark ("*", "**",
"+" or "++", or none, the empty string). -/
def unmarked (r : List Raw) : String × List Raw :=
  let marks := ["*", "**", "++", "+", "-->", "-"]
  let m := r.takeWhile fun | .w t => marks.contains t | _ => false
  ((m.filterMap fun | .w t => if t != "-->" && t != "-" then some t else none | _ => none).headD "", r.drop m.length)

/-- A sentence's derivation mark at its start and its raw items without it. -/
def body (s : String) : String × List Raw := unmarked (rawLex s.toList)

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
  | .agg true _ _ .avg .. => "aggregate average (iff)"
  | .agg false _ _ .avg .. => "aggregate average (if)"
  | .agg true _ _ .max .. => "aggregate max (iff)"
  | .agg false _ _ .max .. => "aggregate max (if)"
  | .agg true _ _ .min .. => "aggregate min (iff)"
  | .agg false _ _ .min .. => "aggregate min (if)"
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
  else if ts.contains (.kw .mutuallyExclusiveSubtypesOf) then
    -- a list of exclusive subtypes declares them
    let listed := ts.takeWhile (· != .kw .mutuallyExclusiveSubtypesOf)
    let (a, as) := Verbalization.splitTok (.kw .comma) listed
    (a :: as).map fun c => c.filterMap fun | .word w => some w | _ => none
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

/-- The reading files of a directory: the names ending in ".md" but README.md and CLAUDE.md, core.md first and the rest
in order of name. -/
def readingsIn (d : String) : IO (List String) := do
  if !(← System.FilePath.isDir d) then return []
  let mut ns : List String := []
  for e in ← System.FilePath.readDir d do
    if e.fileName.endsWith ".md" && e.fileName != "README.md" && e.fileName != "CLAUDE.md" &&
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
"file:", resolved against the package, in the order the file lists them. One with no package.json there ends the
compile: without its readings the app would be another, and its facts would be dropped as no longer said. -/
def fileDeps (p : String) : IO (List String) := do
  let f : System.FilePath := p ++ "/package.json"
  if !(← f.pathExists) then return []
  let parts := (← IO.FS.readFile f).splitOn "\"dependencies\""
  match parts.drop 1 |>.find? (fun t => (t.toList.dropWhile Char.isWhitespace).head? == some ':') with
  | some rest =>
    let ss := jsonStrings ((rest.toList.dropWhile (· != '{')).drop 1)
    let deps := (List.range (ss.length / 2)).filterMap fun i => match ss[2 * i + 1]? with
      | some v =>
        let at_ := (v.drop 5).toString
        if v.startsWith "file:" then some (normPath (if (at_ : System.FilePath).isAbsolute then at_ else p ++ "/" ++ at_))
        else none
      | none => none
    for d in deps do
      if !(← ((d : System.FilePath) / "package.json").pathExists) then
        throw (IO.userError (s!"The package {p} depends on the package {d}, and no package.json is there, so what it " ++
          "says can't be read. Correct the path in the package.json that names it."))
    return deps
  | none => return []

/-- A package's .env as the census reads it: each line that is a sentence (it ends with a period and assigns nothing)
with every quoted value in it masked as ⟦env:o:n⟧, the value's byte offset and length in the file, and each other line
blank, so that no value of it is parsed or printed; with how many lines that are not sentences were left unread. A
quote is a value's as `sentences` reads it: one after a letter or a digit is an apostrophe, and two in a value stand for
one. -/
def maskEnv (text : String) : String × Nat := Id.run do
  let mut out : Array String := #[]
  let mut skipped := 0
  let mut base := 0
  for line in text.splitOn "\n" do
    let mut masked := ""
    let mut quoted := false
    -- the quote before this place ends the value, unless one stands here too
    let mut ended := false
    let mut assigns := false
    let mut prev := ' '
    let mut pos := base
    let mut start := 0
    for c in line.toList ++ [' '] do
      if ended && c != '\'' then
        masked := masked ++ s!"⟦env:{start}:{pos - 1 - start}⟧'"
        quoted := false
        ended := false
      if quoted then ended := c == '\'' && !ended
      else
        if c == '=' then assigns := true
        masked := masked.push c
        if c == '\'' && !prev.isAlphanum then
          quoted := true
          start := pos + 1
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

/-- A value with each mask ⟦env:o:n⟧ in it replaced by the text of the .env (its bytes) the mask stands for, two
quotes there being one. -/
def unmaskEnv (env : ByteArray) (v : String) : String :=
  match v.splitOn "⟦env:" with
  | first :: rest@(_ :: _) => first ++ String.join (rest.map fun part =>
      match part.splitOn "⟧" with
      | spec :: after@(_ :: _) => match envRef ("⟦env:" ++ spec ++ "⟧") with
        | some (o, n) => ((String.fromUTF8? (env.extract o (o + n))).getD "").replace "''" "'" ++ "⟧".intercalate after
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

/-- The sentences with each clause that says what is known to be false read over the fact type that negates its own, and
after them, for each pair a sentence declares (`Explicit Negation Fact Type 'X' negates Fact Type 'Y'`), that no
population holds both. A clause whose fact type nothing negates ends the compile, saying what to declare. -/
def knownFalse (nouns : List Words) (sents : Array (String × String × List Tok)) :
    IO (Array (String × String × List Tok) × List String) := do
  let wordsOf (t : String) : Words := (toks {} (body t).2).filterMap fun | .word w => some w | _ => none
  let mut pairs : List Core.Falsity.Pair := []
  for (_, _, ts) in sents do
    if let [.word "Explicit", .word "Negation", .word "Fact", .word "Type", .lit x, .word "negates", .word "Fact",
        .word "Type", .lit y] := ts then
      match Core.Falsity.pair nouns (wordsOf y) (wordsOf x) with
      | some p => if !pairs.contains p then pairs := pairs ++ [p]
      | none => throw (IO.userError (s!"The fact type '{x}' can't negate '{y}': a fact type and the one that " ++
          "negates it have the same players in the same order"))
  let mut out := #[]
  for (s, m, ts) in sents do
    match Core.Falsity.known pairs (ts.length + 1) ts with
    | .ok ts => out := out.push (s, m, ts)
    | .error _ => throw (IO.userError (s!"No fact type negates the one this sentence says is known to be false, so " ++
        s!"nothing can hold it: {s}\nDeclare one over the same players, and Explicit Negation Fact Type '<it>' " ++
        "negates Fact Type '<the other>'."))
  let said := (pairs.map Core.Falsity.exclusion).filter fun s => !sents.any (·.1 == s)
  return (out ++ said.toArray.map fun s =>
    let (m, raw) := body s
    (s, m, toks { ruled := saysIf raw } raw), said)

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
declares and says each other role with "some" (Core.disjRoles), or which subtype of its noun it is. A sentence whose "or" is
inside one declared reading is not read so: `Each Light is on or off`, where `Light is on or off` is the reading declared. -/
def disjunctiveIn (S : Segmenter) (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat)))
    (ts : List Tok) : Option Obj :=
  if ts.contains (.word "or") then
    ((Verbalization.parse S (orKws ts)).map Core.Wording.plain).filter fun
      | .disj e x as | .deontic _ (.disj e x as) => (Core.disjRoles res e x as).isSome
      | .choice .. | .deontic _ (.choice ..) => true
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

def unbump (m : Std.HashMap String (Nat × String)) (k : String) : Std.HashMap String (Nat × String) :=
  match m.get? k with
  | some (n + 2, e) => m.insert k (n + 1, e)
  | _ => m.erase k

/-- A reading with each role's bound adjective said bare, as part of the text before its noun. -/
def bareOf (r : Verbalization.BReading) : Verbalization.BReading :=
  { r with mids := r.mids.map fun m => (m.1 ++ m.2.1, [], m.2.2) }

/-- The words of a reading besides its players', which a reading of subtypes of them says too. -/
def predicateOf (r : Verbalization.BReading) : String :=
  "\t".intercalate (((r.mids.map fun m => " ".intercalate m.1 ++ "-" ++ " ".intercalate m.2.1)) ++ [" ".intercalate r.tail])

/-- The declared readings that bind a clause's adjectives, and the subtype pairs. -/
structure Binding where
  ds : List Verbalization.BReading
  sp : List (Words × Words)
  /-- the declared readings, to look one up -/
  known : Std.HashSet Verbalization.BReading
  /-- those of each predicate -/
  predicates : Std.HashMap String (List Verbalization.BReading)
  /-- those with a bound adjective by how each is said bare, the first of each -/
  bound : Std.HashMap Verbalization.BReading Verbalization.BReading
  /-- the same by the predicate of what is said bare, each beside it -/
  bares : Std.HashMap String (List (Verbalization.BReading × Verbalization.BReading))
  /-- the value types, whose values are filed nowhere -/
  values : List Words
  /-- the readings of functions over any value, `Value is Value times Value` -/
  generic : List Verbalization.BReading
  /-- whether `X exists` and `X is a Y` say what is filed, or a sentence with one is read in other words first -/
  filed : Bool := true

def Binding.of (ds : List Verbalization.BReading) (sp : List (Words × Words)) (values : List Words := []) : Binding :=
  let bound := (ds.filter fun d => d.mids.any (!·.2.1.isEmpty)).map fun d => (bareOf d, d)
  { ds, sp, values, generic := ds.filter (·.nouns.contains Core.valueNoun), known := Std.HashSet.ofList ds
    predicates := ds.foldl (fun m d => m.insert (predicateOf d) (d :: m.getD (predicateOf d) [])) {}
    bound := Core.byFirst bound
    bares := Core.byKey (predicateOf ·.1) bound }

/-- A clause's reading where no fact type declares it but it says a declared reading's bound adjectives bare: the
declared reading, said of the clause's own players, each the declared one or a subtype of it. The roles are the clause's
in the same order, since Halpin's hyphen binds an adjective to a role's noun and moves no role ("App has navigable
Domain" reads "App has navigable- Domain"). Any other reading is itself. -/
def Binding.bare (b : Binding) (r : Verbalization.BReading) : Verbalization.BReading :=
  if b.known.contains r then r else
  let own := fun (d : Verbalization.BReading) =>
    { r with mids := (r.mids.zip d.mids).map fun (m, n) => (n.1, n.2.1, m.2.2) }
  (b.bound[r]?.orElse fun _ => ((b.bares.getD (predicateOf r) []).find? fun d =>
    Core.specializesReading b.sp r d.1).map (own ·.2)).getD r

/-- An atom whose reading Binding.bare reads. -/
def Binding.atom (b : Binding) (a : Verbalization.Atom) : Verbalization.Atom := { a with r := b.bare a.r }

/-- The name of a role of these clauses, for one that says it without the adjective that the role binds, or without that
one's hyphen: `Top is the max of Mark`, of `Person has best- Top`. -/
def inRole (clauses : List Verbalization.Atom) (n : Words × Option Nat) : Words × Option Nat :=
  let roles := clauses.flatMap fun a => (a.ts.zipIdx.filter fun t => t.1.sub == n.2 && t.1.val.isNone).map fun t =>
    Core.roleWords a.r t.2
  if roles.contains n.1 then n else
    match (roles.filter fun w => Verbalization.unhyph w == n.1 || clauses.any fun a => a.r.mids.any fun m =>
        m.2.2 == n.1 && Verbalization.hyph m.2.1 ++ m.2.2 == w).eraseDups with
    | [w] => (w, n.2)
    | _ => n

/-- Each clause of a rule, a join subset, an aggregate, a prohibition, a For-each sentence, a disjunctive mandatory, a
choice over the roles of fact types or facts said, its reading read by Binding.bare. -/
def Binding.clauses (b : Binding) : Verbalization.Obj → Verbalization.Obj
  | .quantified q a p adj n t => Core.DesignReadings.qualify b.ds q a p adj n t
  | .rule i c as => .rule i (b.bare c) (as.map fun p => (p.1, b.bare p.2))
  | .drule i c as => .drule i (b.atom c) (as.map fun p => (p.1, b.atom p.2))
  | .jrule i cs as => .jrule i (cs.map b.atom) (as.map fun p => (p.1, b.atom p.2))
  | .agg i c v f x as =>
    let (c, as) := (b.atom c, as.map fun p => (p.1, b.atom p.2))
    .agg i c (inRole [c] v) f (inRole (as.map (·.2)) x) as
  | .impossible d as => .impossible d (as.map b.atom)
  | .forEach xs x a => .forEach xs x (b.atom a)
  | .disj e x as => .disj e x (as.map b.atom)
  | .choiceOf h xs x as => .choiceOf h xs x (as.map b.atom)
  | .deontic d o => .deontic d (b.clauses o)
  | .fact r vs => .fact (b.bare r) vs
  | o => o

/-- Whether a sentence declares a reading, of its own nouns or of supertypes of them. -/
def Binding.declares (b : Binding) (r : Verbalization.BReading) : Bool :=
  b.known.contains r || (b.predicates.getD (predicateOf r) []).any (Core.specializesReading b.sp r)

/-- Whether a sentence constrains or derives, and neither declares nor states anything. -/
def claims (o : Verbalization.Obj) : Bool :=
  match (Core.underModal o).2 with
  | .fact .. | .factType .. | .readings .. | .entityType .. | .valueType .. | .possible .. | .objectifies .. => false
  | _ => true

/-- Whether a clause says a function over any value of values of its own: `that Amount is that Price times that Quantity`. -/
def Binding.applies (b : Binding) (r : Verbalization.BReading) : Bool :=
  b.generic.any fun d => Core.saysFn (fun n0 n => n0 == n || Core.Join.isSubOf b.sp b.sp.length n n0 ||
    n0 == Core.valueNoun && Core.Join.valueIn b.sp b.values.contains n) d r

/-- Whether a clause says a declared fact type, or a function, or denies one, or says what an instance is, what identifies
it or how two values compare. Where a rule says "some" and "that", a value compared is one of those it says so, or by its
number, or the one that another clause says by its noun alone too (bares). -/
def Binding.clause (b : Binding) (a : Verbalization.Atom) (bound : Bool := true) (bares : List Words := []) : Bool :=
  let r := b.bare a.r
  b.declares r || b.applies r || (Core.Denied.affirm b.declares 0 { a with r }).isSome ||
    (Core.Join.subAtomIn b.sp a).isSome ||
    (Core.Join.cmpAtomIn b.sp (fun _ => none) a).isSome &&
      (!bound || a.ts.zipIdx.all fun (t, j) => t.q != .bare || t.sub.isSome || t.val.isSome ||
        bares.contains (Core.Join.nounAt r j))

/-- The nouns that the clauses of a sentence say alone, but for those that only compare. -/
def Binding.saidBare (b : Binding) (as : List Verbalization.Atom) : List Words :=
  as.flatMap fun a => if (Core.Join.cmpAtomIn b.sp (fun _ => none) a).isSome then [] else
    a.ts.zipIdx.filterMap fun (t, j) =>
      if t.q == .bare && t.sub.isNone && t.val.isNone then some (Core.Join.nounAt (b.bare a.r) j) else none

/-- Whether a clause of a rule, other than a comparison, says an object, or one that may be it by the subtypes declared. -/
def Binding.holds (b : Binding) (k : Core.Named.Key) (as : List (Bool × Verbalization.Atom)) : Bool :=
  let sub := Core.Join.isSubOf b.sp b.sp.length
  as.any fun (no, a) => !no && (Core.Join.cmpAtomIn b.sp (fun _ => none) a).isNone && a.ts.zipIdx.any fun (t, j) =>
    let n := Core.Join.nounAt (b.bare a.r) j
    if n == k.1 then t.sub == k.2 else sub n k.1 || sub k.1 n

/-- A sentence with each clause that says several predicates of one subject as a clause for each, and each that says only
that an instance is there, or what it is, as the identity it says (Core.Conjoined.read); and an object that a rule
concludes and only a comparison names with the value it names (Core.Named.read). -/
def Binding.apart (b : Binding) (o : Verbalization.Obj) : Verbalization.Obj :=
  Core.Named.read b.holds (Core.Conjoined.read (fun r => b.declares (b.bare r)) (fun a => b.clause a false)
    (fun n => b.filed && !Core.Join.valueIn b.sp b.values.contains n && n != Core.Join.instanceNoun) o)

/-- A sentence with its clauses apart (Binding.apart), each read by Binding.clauses, and each that says "not" of a
declared fact type as the denial it is (Core.Denied.denials). -/
def Binding.read (b : Binding) (o : Verbalization.Obj) : Verbalization.Obj :=
  Core.Denied.denials b.declares (b.clauses (b.apart o))

/-- Whether a sentence constrains or derives by declared fact types alone. -/
def Binding.says (b : Binding) (o : Verbalization.Obj) : Bool :=
  let o := b.apart o
  claims o && match (Core.underModal o).2 with
  | .rule _ c as => b.clause (Core.bareAtom c) false && as.all fun a => b.clause (Core.bareAtom a.2) false
  | .ring _ r | .combination _ r => b.declares r
  | .forEach _ _ a => match Core.splitAnd a.r with
    | some rs => b.clause a || rs.all fun r => b.declares (b.bare r.1)
    | none => b.clause a
  | .choice _ x cs => cs.all fun c => b.declares ⟨x, [], c⟩ || (Core.subtypeSaid b.sp x c).isSome
  | .impossible _ as => as.all fun a => b.clause a && a.ts.all fun t => t.q != .moreThanOne && t.q != .theSame
  | o => let as := Core.sentenceAtoms o
    as.all (b.clause · true (b.saidBare as))

/-! ### In other words -/

/-- Whether a fact type's sentence is written as a declaration: with no parenthesis, quotation mark or colon, which no
reading says. -/
def plainly (raw : List Raw) : Bool := raw.all fun
  | .p _ => false
  | .w s => !s.contains '(' && !s.contains ')'
  | _ => true

/-- What the sentences say of each Verbalization Pattern by a predicate, with the pattern. -/
def patternTexts (raws : List (List Raw)) (pred : List String) : List (String × String) := raws.filterMap fun
  | .w "Verbalization" :: .w "Pattern" :: .lit p :: rest => match saysWords pred rest with
    | some [.lit v] => some (p, v)
    | _ => none
  | _ => none

/-- Items in runs, each of capitalized words or of others: an object type's name, or a predicate's words. -/
def runs : List Raw → List (Bool × List Raw)
  | [] => []
  | i :: is =>
    let up := match i with | .w s => (s.toList.head?.map Char.isUpper).getD false | _ => false
    match runs is with
    | (b, js) :: rest => if b == up then (b, i :: js) :: rest else (up, [i]) :: (b, js) :: rest
    | [] => [(up, [i])]

/-- A fact type's sentence with a reading after a slash that says words before its first object type (`Person was born in
Country / the birth of Person occurred in Country`): the sentence without that reading, and the forms of a clause said in
it, each read as the first reading says it. What stands for each object type in the one stands for it in the other. -/
def frontReadings (raw : List Raw) : List Raw × List Core.Wording.Reads :=
  let marks := raw.reverse.takeWhile fun | .w s => ["*", "**", "+", "++"].contains s | _ => false
  let slash : Raw := .w "/"
  let readings := ((raw.take (raw.length - marks.length)).splitBy fun a b => a != slash && b != slash).filter (· != [slash])
  match readings with
  | first :: others =>
    let front := fun (r : List Raw) => (runs r).length > 1 && ((runs r).head?.map (!·.1)).getD false
    let parts := fun (r : List Raw) => (runs r).flatMap fun (up, is) =>
      if up then [Core.Wording.Part.any (String.intercalate " " (is.map fun | .w s => s | _ => ""))] else is.map .said
    let rows := (others.filter front).flatMap fun r =>
      [{ form := parts r, as := [parts first] }, { form := .any "" :: parts r, as := [.any "" :: parts first] }]
    if rows.isEmpty then (raw, [])
    else ([slash].intercalate (first :: others.filter (!front ·)) ++ marks.reverse, rows)
  | [] => (raw, [])
/-- The forms a sentence may be said in besides the one it is read as, which the metamodel says of its Verbalization
Patterns: those of declarations, which are read before any noun is known, each with the derivation mark it is said with,
and the others. -/
structure Wordings where
  declaring : List (String × Core.Wording.Reads) := []
  others : List Core.Wording.Reads := []

def Wordings.of (raws : List (List Raw)) : Wordings :=
  let forms := patternTexts raws ["has", "Pattern", "Form"]
  let families := patternTexts raws ["is", "in", "Pattern", "Family"]
  let rows := (patternTexts raws ["is", "read", "as", "Pattern", "Form"]).flatMap fun (p, as) =>
    ((forms.lookup p).toList.flatMap sentences).map fun form =>
      (["declaration", "subtyping"].contains ((families.lookup p).getD ""), (body form).1,
        ({ form := (body form).2.map Core.Wording.partOf
           as := (sentences as).map fun s => (rawLex s.toList).map Core.Wording.partOf
           mark := (body form).1 } : Core.Wording.Reads))
  { declaring := (rows.filter (·.1)).map (·.2), others := (rows.filter (!·.1)).map (·.2.2) }

/-- A declaration said in other words, as those it is read as, by the forms said with its derivation mark before the
others. Each is under the sentence's own mark or else the one its form is said with; where some of these forms are said
with a mark, the others are under none. No noun is known yet, so capitalized words name one. -/
def Wordings.declaration (w : Wordings) (m : String) (raw : List Raw) : List (String × List Raw) :=
  let (own, others) := w.declaring.partition (·.1 == m)
  match Core.Wording.asRead (·.all fun s => (s.toList.head?.map Char.isUpper).getD false) ((own ++ others).map (·.2))
      (fun r => some [r]) raw with
  | some rs =>
    let rs := rs.map unmarked
    rs.map fun (n, r) => (if m == "" || n == "" && rs.any (·.1 != "") then n else m, r)
  | none => [(m, raw)]

/-- What a function makes of a list, so many members at a time, side by side. -/
def sideBySide {α β : Type} (size : Nat) (f : List α → β) (xs : List α) : List β :=
  let parts := (List.range ((xs.length + size - 1) / size)).foldl (init := (#[], xs)) fun (ts, xs) _ =>
    let part := xs.take size
    (ts.push (Task.spawn fun _ => f part), xs.drop size)
  parts.1.toList.map Task.get

/-- The sentences' tokens, each declaration in other words as those it is read as, with the forms a sentence may be said
in besides, those of the sentences' own readings first (frontReadings). -/
def Wordings.read (raws : List (String × String × List Raw)) : Wordings × Array (String × String × List Tok) :=
  let w := Wordings.of (raws.map (·.2.2))
  let fronts := sideBySide 500 (fun part => part.map fun (s, m, raw) => (s, m, frontReadings raw)) raws
  ({ w with others := (fronts.flatMap fun part => part.flatMap (·.2.2.2)) ++ w.others },
    ((sideBySide 1 (fun parts => parts.flatMap fun part => part.flatMap fun (s, m, raw, _) =>
      (w.declaration m raw).map fun (m, raw) => (s, m, tokens raw)) fronts).flatten).toArray)

/-- The reference modes said with a colon, by a unit (`Weight(kg:)`), as the metamodel says that they are. -/
def unitModes (raws : List (String × String × List Raw)) (objs : Array Obj) : Array (String × Obj) :=
  let kind : Verbalization.BReading := ⟨["Reference", "Mode"], [(["is", "of"], [], ["Reference", "Mode", "Type"])], []⟩
  if !(Core.declared objs.toList).contains kind then #[] else
  (raws.filterMap fun (s, _, raw) => raw.findSome? fun
    | .ref m => if m.endsWith ":" then some (s, Obj.fact kind [(m.dropEnd 1).toString, "unit-based"]) else none
    | _ => none).toArray.filter fun (_, o) => !objs.contains o

/-- How a sentence is read by the declarations there are: with a resolver of their readings, the binding of their
adjectives, and the forms sentences are said in besides. -/
structure Phrasing where
  S : Segmenter
  b : Binding
  res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))
  rows : List Core.Wording.Reads
  entities : List Words
  /-- the declared readings, one of each fact type -/
  facts : List Verbalization.BReading
  /-- an object type for the name of the value type that its reference mode stands for -/
  modes : List (String × Words)
  /-- each adjective that a declared reading binds, with its noun -/
  bound : List (Words × Words)
  /-- what the reference mode of each object type says -/
  refs : List (Words × Words)

/-- The sentences that a compound reference scheme abbreviates are among the declarations: a part of an identifier is a
value that its role holds. -/
def Phrasing.of (S : Segmenter) (rows : List Core.Wording.Reads) (said : List Obj) : Phrasing :=
  let objs := Core.withCompounds said
  { S, rows, res := Core.resolveIn (Core.namedOf objs) (Core.altsOf objs), facts := Core.declared objs
    refs := Core.InFull.refsOf objs
    modes := objs.flatMap fun
      | .entityType n m =>
        let m := String.ofList (m.toList.filter fun c => c != '.' && c != ':')
        if m == "" || !(Core.refParts m).isEmpty then [] else
          [(s!"{" ".intercalate n}_{m}", n), (s!"{m}Value", n), (m, n)]
      | _ => []
    bound := ((Core.declared objs).flatMap fun r => r.mids.filterMap fun m =>
      if m.2.1.isEmpty then none else some m.2).eraseDups
    entities := (objs.filterMap fun | .entityType n _ => some n | _ => none) ++ (Core.subtypePairs objs).map (·.1)
    b := Binding.of (Core.declared objs ++ (Core.altsOf objs).map (·.2)) (Core.subtypePairs objs) (Core.valueNouns objs) }

/-- Whether a fact type's sentence may say something else: it is written as no declaration is, or says the words of a
form. -/
def Phrasing.doubts (rows : List Core.Wording.Reads) (raw : List Raw) : Obj → Bool
  | .factType .. | .readings .. => !plainly raw || Core.Cycles.endsStrongly raw ||
    rows.any fun w => Core.Wording.mayFit w.form raw
  | _ => false

/-- Tokens as one of the passes reads them, where they constrain or derive by declared fact types alone. -/
def Phrasing.reads (p : Phrasing) (ts : List Tok) : Option Obj :=
  ((parseSentence p.S ts).map Core.Wording.plain).filter p.b.says |>.orElse fun _ =>
  (Core.Apart.relatively (Core.compared p.S) ts).filter p.b.says |>.orElse fun _ =>
  (Core.restrictedIn p.S (Core.Denied.resolved p.res) ts).filter p.b.says |>.orElse fun _ =>
  (Core.Apart.relatively (Verbalization.relative p.S) ts).filter p.b.says |>.orElse fun _ =>
  (Core.Apart.relatively (Core.foldRelative p.S) ts).filter p.b.says |>.orElse fun _ =>
  (Core.DesignReadings.qualifiedRule p.S (fun r => (p.res r).isSome) ts).filter p.b.says |>.orElse fun _ =>
  (disjunctiveIn p.S p.res ts).filter p.b.says |>.orElse fun _ =>
  ((Core.Apart.listed ts).bind (parseSentence p.S)).filter p.b.says

/-- A sentence as one of them reads it. -/
def Phrasing.passes (p : Phrasing) (raw : List Raw) : Option Obj := p.reads (tokens raw)

/-- A count, or another fold, with clauses before it that say of whom it is made (Core.Zeros.conditioned): `Request has
Recall Count iff that Request is answered and Recall Count is the count of Recall where ...`. -/
def Phrasing.conditioned (p : Phrasing) (raw : List Raw) : Option (List Obj) := do
  let (i, pre, post) ← Verbalization.breakConn (tokens raw)
  let (a0, as) := Verbalization.splitTok (.kw .andKw) post
  let (first, fold :: rest) := (a0 :: as).span fun c => !c.any (· matches .kw (.aggOf _)) | none
  if first.isEmpty then none else
  let fold := match fold with | .kw .that :: c => c | c => c
  let say := fun (cs : List (List Tok)) => pre ++ .kw (if i then .iff else .ifKw) :: [Tok.kw .andKw].intercalate cs
  let o ← p.reads (say (fold :: rest))
  let .drule _ _ scope := Core.boundOf (← p.reads (say first)) | none
  Core.Zeros.conditioned scope o

/-- The clause that items say, where it says a declared fact type. -/
def Phrasing.atom (p : Phrasing) (raw : List Raw) : Option Verbalization.Atom :=
  ((Verbalization.parseAtom p.S (tokens raw)).map fun a => { a with r := p.b.bare a.r }).filter fun a =>
    (p.res a.r).isSome

/-- An object type by its name, or by that of the value type its reference mode stands for, as NORMA names it:
`Gender_code` of Gender(.code), `kgValue` of Weight(kg:) and `URL` of Site(URL). -/
def Phrasing.type (p : Phrasing) (raw : List Raw) : Option Words :=
  let words := raw.filterMap fun | .w s => some s | _ => none
  if words.length != raw.length then none
  else if p.S.nounOK words then some words else p.modes.lookup (" ".intercalate words)

/-- The roles that an object type or a subtype of it plays. -/
def Phrasing.plays (p : Phrasing) (n : Words) : List (Verbalization.BReading × Nat) :=
  p.facts.flatMap fun r => (Core.Counts.rolesOf r).filterMap fun j =>
    if Core.Join.isSubOf p.b.sp p.b.sp.length (Core.Join.nounAt r j) n then some (r, j) else none

/-- The roles that the values of an object type stand at: those it plays, and those of each entity type that it
identifies. -/
def Phrasing.holds (p : Phrasing) (n : Words) : List (Verbalization.BReading × Nat) :=
  (p.plays n ++ (Core.InFull.identifies p.refs n).flatMap p.plays).eraseDups

/-- The role that an object type's name and its other player's in one word say, a dot between them, with its unit or
none, as Halpin writes it: `Person.height(cm)`, `Person.weight`. -/
def Phrasing.dotted (p : Phrasing) (raw : List Raw) : Option (Verbalization.BReading × Nat) := do
  let .w last ← raw.getLast? | none
  match last.splitOn "." with
  | [who, role] =>
    let n ← p.type (raw.dropLast ++ [.w who])
    match (p.plays n).filter fun (r, i) => r.mids.length == 1 &&
        Core.Until.oneWord (Core.Join.nounAt r (1 - i)) == role.toLower with
    | [(r, i)] => some (r, 1 - i)
    | _ => none
  | _ => none

/-- The role that is named in a reading, `Height in Person has Height`, or by a dot (Phrasing.dotted). -/
def Phrasing.role (p : Phrasing) (raw : List Raw) : Option (Verbalization.BReading × Nat) :=
  (p.dotted (match raw.getLast? with | some (.ref _) => raw.dropLast | _ => raw)).orElse fun _ => do
  let (who, r) ← Core.Counts.cut ["in"] raw
  let a ← p.atom (((Core.Counts.quoted r).map (·.1)).getD r)
  some (a.r, ← Core.Counts.roleNamed a who)

/-- A number of things in the words that a question or a condition may say it in: `more than 2`, `fewer than 3`,
`at most 1`. -/
partial def numbers : List Tok → List Tok
  | .word "is" :: rest => .word "is" :: skip rest
  | .word a :: .word "than" :: .lit n :: rest => match n.toNat?, a, noun rest with
    | some k, "more", some r => .kw (.quant (.atLeast (k + 1))) :: numbers r
    | some k, "fewer", some r | some k, "less", some r => .kw (.quant (.atMost (k - 1))) :: numbers r
    | _, _, _ => .word a :: numbers (.word "than" :: .lit n :: rest)
  | .word "at" :: .word "most" :: .lit "1" :: rest => one .atMostOne rest
  | .word "at" :: .word "least" :: .lit "1" :: rest => one .atLeastOne rest
  | .word "exactly" :: .lit "1" :: rest => one .exactlyOne rest
  | .kw .moreThanOne :: rest => one (.atLeast 2) rest
  | t :: rest => t :: numbers rest
  | [] => []
where
  noun : List Tok → Option (List Tok)
    | .word "instances" :: .word "of" :: r => some r
    | r@(.word w :: _) => if (w.toList.head?.map Char.isUpper).getD false then some r else none
    | _ => none
  one (q : Quant) (rest : List Tok) : List Tok := .kw (.quant q) :: numbers ((noun rest).getD rest)
  skip : List Tok → List Tok
    | .word a :: .word "than" :: rest => .word a :: .word "than" :: numbers rest
    | r => numbers r

/-- What a sentence says whose clauses say how many there are, said with no number (Core.Counts.rule). -/
def Phrasing.counted (p : Phrasing) (raw : List Raw) : Option (List Obj) :=
  let read := fun (f : List Tok → Option Obj) => do
    let o := p.b.clauses (← f (numbers (tokens raw)))
    if p.b.says (Core.Counts.uncounted o) then Core.Counts.rule Core.Counts.saysMany o else none
  (read (Verbalization.parseRaw p.S)).orElse fun _ => read (Core.Apart.relatively (Verbalization.relRule p.S))

/-- What a sentence says in its own words: as one of the passes reads it, or as a fold of those of whom some clauses hold
(Phrasing.conditioned), or with a number in a condition
(Phrasing.counted), or as a bound on a count (Core.Counts.said) or on values (Core.Bounds.said), or as what may become of
a value (Core.Until.said) or how two stand to each other (Core.Until.existing), or as an order of positions
(Core.Sequences.said), or as that no longer way leads around a fact (Core.Cycles.strongly). -/
def Phrasing.direct (p : Phrasing) (raw : List Raw) : Option (List Obj) :=
  ((p.passes raw).map ([·])).orElse fun _ => (p.conditioned raw).orElse fun _ => (p.counted raw).orElse fun _ =>
  (Core.Counts.said p.entities.contains p.atom raw).orElse fun _ =>
  (Core.Bounds.said p.type p.holds p.role raw).orElse fun _ => (Core.Until.said p.type p.plays raw).orElse fun _ =>
  (Core.Until.existing p.type p.plays raw).orElse fun _ => (Core.Sequences.said p.facts raw).orElse fun _ =>
  Core.Cycles.strongly (fun r => (p.atom r).map (·.r)) raw

/-- What a sentence says: in its own words, or with each bound adjective before its quantifier (Core.Adjective.moved), or
else as the forms its words are read as, which may be said in other words themselves, up to a depth. -/
def Phrasing.read (p : Phrasing) (n : Nat) (raw : List Raw) : Option (List Obj) :=
  (p.direct raw).orElse fun _ => ((Core.Adjective.moved p.bound raw).bind p.direct).orElse fun _ =>
    match n with
    | 0 => none
    | n + 1 => Core.Wording.readAs p.S.nounOK p.rows (p.read n) raw

/-- The tests of the sentences that say what may become of a value, which are asked of a change (Core.Until), given what
each sentence gives of the constraints. The role a sentence speaks of holds one value at a time by a uniqueness
constraint of the schema. -/
def updatesOf (S : Core.CSchema) (each : List (Core.CSchema × String)) : Except String (List Core.Join.JRule) :=
  (each.filter fun (_, s) => Core.Until.spoken (body s).2).foldlM (init := []) fun out (d, s) =>
    if d.tests.all (Core.Until.single S.ucs) then .ok (out ++ d.tests) else
      .error s!"nothing says that the role holds at most one value at a time, so it has no old one and no new one: {s}"

/-- The forms that a sentence with a derivation mark may be said in: those with no mark, and those with its own, which a
stored rule has too (`**`, `++`). -/
def Phrasing.under (p : Phrasing) (m : String) : Phrasing := { p with rows := p.rows.filter fun w => m.startsWith w.mark }

/-- A fact said in other words, as one of a declared fact type. -/
def Phrasing.fact (p : Phrasing) (raw : List Raw) : Option (List Obj) :=
  Core.Wording.asRead p.S.nounOK p.rows (fun r => match parseSentence p.S (tokens r) with
    | some o@(.fact r _) => if (p.res r).isSome then some [o] else none
    | _ => none) raw

/-- `Person 'Cy' exists` as the fact that files the instance under its object type. A value type's values are filed
nowhere. -/
def Phrasing.exists (p : Phrasing) : Obj → Option (List Obj)
  | .fact ⟨n, [], ["exists"]⟩ [v] =>
    if (p.res Core.Join.instOfReading).isSome && p.S.nounOK n && !Core.Join.valueIn p.b.sp p.b.values.contains n then
      some [.fact Core.Join.instOfReading [v, " ".intercalate n]]
    else none
  | _ => none

/-! ### A question in the words of the readings

`what Academic occupies some Room that is in Building '69'?` is read as a rule that concludes what is asked for: each
"what" is one of the things that the conclusion says, and a clause that leaves its subject out has the question's first.
A question with no "what" asks whether there is one. -/

/-- The noun that tokens open with, with its number. -/
def nounOf (S : Segmenter) (ts : List Tok) : Option (Words × Option Nat × List Tok) :=
  let ws := ts.takeWhile (· matches .word _)
  let n := (S.nounSplit (ws.filterMap fun | .word w => some w | _ => none)).1
  if n.isEmpty || !S.nounOK n then none else
    match ts.drop n.length with
    | .sub k :: rest => some (n, some k, rest)
    | rest => some (n, none, rest)

/-- A question as clauses, and what it asks for: what each "what" says, or whether there is what its first noun says. -/
structure Asked where
  clauses : List (List Tok)
  things : List (Words × Term)
  whether : Bool
deriving Repr

/-- The clauses that a question's tokens say, each "and" between two of them where `every`, and else only one that a
clause opens after. What follows a count belongs to it. -/
def clausesOf (every : Bool) (ts : List Tok) : List (List Tok) :=
  go [] ts
where
  go (acc : List Tok) : List Tok → List (List Tok)
    | [] => [acc.reverse]
    | .kw (.aggOf f) :: rest => [acc.reverse ++ .kw (.aggOf f) :: rest]
    | .kw .andKw :: rest => acc.reverse :: go [] rest
    | .word "and" :: rest =>
      if every || rest.head? == some (.word "what") then acc.reverse :: go [] rest else go (.word "and" :: acc) rest
    | t :: rest => go (t :: acc) rest

/-- Each "what" as "that", with the things asked for in the order they are said in: one said twice has a number. -/
def whats (S : Segmenter) (ts : List Tok) : List Tok × List (Words × Term) :=
  let said := all ts
  let twice := fun n => 1 < (said.filter (·.1 == n)).length
  go twice [] ts
where
  all : List Tok → List (Words × Option Nat)
    | .word "what" :: rest => ((nounOf S rest).map fun x => (x.1, x.2.1)).toList ++ all rest
    | _ :: rest => all rest
    | [] => []
  go (twice : Words → Bool) (seen : List (Words × Term)) : List Tok → List Tok × List (Words × Term)
    | .word "what" :: rest => match nounOf S rest with
      | some (n, k, _) =>
        let k' := if k.isNone && twice n then some (50 + (seen.filter (·.1 == n)).length + 1) else k
        let (ts, xs) := go twice (seen ++ [(n, { sub := k' })]) rest
        let ts := if k'.isSome && k.isNone then ts.take n.length ++ .sub k'.get! :: ts.drop n.length else ts
        (.kw .that :: ts, if seen.any (fun s => s.1 == n && s.2.sub == k') then xs else (n, { sub := k' }) :: xs)
      | none => let (ts, xs) := go twice seen rest; (.word "what" :: ts, xs)
    | t :: rest => let (ts, xs) := go twice seen rest; (t :: ts, xs)
    | [] => ([], [])

/-- A question's clauses, each with a subject, and what is asked for. -/
def askedOf (S : Segmenter) (every : Bool) (raw : List Raw) : Option Asked := do
  let ts := numbers (toks { start := false, ruled := true } raw)
  -- the first noun, which is asked about where no "what" is
  let opening := match ts with | .kw .someKw :: r | .kw .that :: r | .word "what" :: r => r | r => r
  let (n, k, after) ← nounOf S opening
  let first : Term := match after with | .lit v :: _ => { sub := k, val := some v } | _ => { sub := k }
  let (ts, things) := whats S (match ts with | .kw .someKw :: r => .kw .that :: r | r => r)
  let subject : List Tok := .kw .that :: n.map .word ++ (match things.find? (·.1 == n) with
    | some (_, t) => t.sub.toList.map .sub | none => k.toList.map .sub) 
  let subject := match first.val with | some v => subject.drop 1 ++ [.lit v] | none => subject
  let full := fun (c : List Tok) => match c with
    | .kw .that :: _ | .kw .someKw :: _ | .kw .notTrue :: _ | .kw .no :: _ => c
    | c => if (nounOf S c).isSome then c else subject ++ c
  some { clauses := (clausesOf every ts).map full, things := if things.isEmpty then [(n, first)] else things
         whether := things.isEmpty }

/-- What says the things asked for. -/
def Asked.head (a : Asked) (text : String) : Verbalization.Atom :=
  ⟨⟨(a.things.headD ([], {})).1, a.things.tail.map (["with"], [], ·.1), text.splitOn " "⟩, a.things.map (·.2)⟩

/-- What a question is compiled from: the sentences read, what says its things, and the fact types it adds. -/
structure Compiling where
  sp : List (Words × Words)
  value : Words → Bool
  res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))
  made : List (Verbalization.BReading × String) := []
  base : List (String × Core.Ask.Query) := []

def Compiling.rule (c : Compiling) (o : Verbalization.Obj) : Option Core.Join.JRule :=
  (Core.Join.jruleOfIn c.sp c.value (fun r => ((c.made.lookup r).map (·, none)).orElse fun _ => c.res r) o).map (·.2)

/-- A query for a fact type of its own: by the rule it is derived by, or by each of its rules. -/
def Compiling.by (c : Compiling) (r : Verbalization.BReading) (q : Core.Ask.Query) : Option Compiling := do
  let k ← c.made.lookup r
  let q := Core.Question.over (fun k => c.base.lookup k) q
  some { c with base := (k, match c.base.lookup k with | some p => .union p q | none => q) :: c.base }

/-- One sentence more, that declares a fact type or is a rule of it. -/
def Compiling.with (c : Compiling) : Verbalization.Obj → Option Compiling
  | .factType r _ => if (c.made.lookup r).isSome then some c else
      some { c with made := (r, s!"asked {c.made.length}") :: c.made }
  | o@(.drule _ h _) => do
    let r ← c.rule o
    -- what nests deepest is matched last, so that the query is as shallow as it can be
    let (said, no) := r.legs.partition (!·.neg)
    let (own, given) := said.partition fun l => (c.base.lookup l.ft).isSome
    c.by h.r (← Core.Question.queryOf { r with legs := given ++ own ++ no })
  | .agg i h v f x as => do
    let k := Core.freshSub (h :: as.map (·.2))
    let h' := Core.foldAtom h v k
    let r ← c.rule (.drule i h' as)
    let al := Core.Join.linksIn c.sp (h' :: as.map (·.2))
    let a ← Core.aggOfJ al (Core.Join.keysOf al (h' :: as.map (·.2))) h' (v.1, some k) f x as r
    c.by h.r (← Core.Question.aggQuery a)
  | _ => some c

/-- The rules by which clauses say an atom, beside other fact types that only the question has. A clause may compare a
value with one that it says, `has some Amount that is at least 200`, as a rule's may (Core.compared). -/
def Phrasing.saying (p : Phrasing) (head : Verbalization.Atom) (others : List Verbalization.BReading)
    (clauses : List (List Tok)) : Option (List Verbalization.Obj) := do
  let ts := Verbalization.atomToks head ++ .kw .iff :: [Tok.kw .andKw].intercalate clauses
  let asked := head.r :: others
  let b : Binding := { p.b with known := asked.foldl (fun m r => m.insert r) p.b.known }
  let res := fun r => if asked.contains r then some ("", none) else p.res r
  let read := fun (f : List Tok → Option Verbalization.Obj) => do
    let o := Core.InFull.raise p.b.sp p.refs res (b.clauses (← f ts))
    guard (b.says (Core.Counts.uncounted o))
    match Core.Counts.rule Core.Counts.saysMany o with
    | some os => some os
    | none => if Core.Counts.uncounted o == o then some [o] else none
  ((read (Verbalization.parseRaw p.S)).orElse fun _ => read (Core.Apart.relatively (Verbalization.relRule p.S))).orElse
    fun _ => read (Core.Apart.relatively (Core.compared p.S))

/-- The rules of a count that a question asks: it is 0 for whoever there is nothing to count of (Core.Zeros). Who there is,
is every instance of an entity type, and for values those of which the question's other clauses hold. -/
def Phrasing.zeros (p : Phrasing) (seen : Words → Option Verbalization.BReading) (o : Verbalization.Obj) (clauses : List (List Tok)) :
    List Verbalization.Obj :=
  let given : Option (List Verbalization.Obj) := do
    let t ← Core.Zeros.tallyOf o
    let v := Core.Join.nounAt t.head.r t.number
    let others := clauses.filter fun c => !(List.range c.length).any fun i => (nounOf p.S (c.drop i)).any (·.1 == v)
    let zero := fun (t : Core.Zeros.Tally) => t.zero (fun r => (p.res r).isSome) seen
    let values := !(Core.Zeros.valued seen [t]).isEmpty
    if others.isEmpty || !values then
      guard (!values || (t.there seen).all fun a => a.2.r.tail.isEmpty || (p.res a.2.r).isSome)
      return zero t
    let who ← p.saying ⟨t.scope, t.free.map fun x => { sub := x.2.sub }⟩ [] others
    return .factType t.scope true :: who ++ zero { t with clauses := (false, ⟨t.scope, t.those⟩) :: t.clauses }
  given.getD []

/-- Tokens with the first thing that they name by its value named by a variable instead: its object type, its value, and
the tokens. -/
def heldFirst (S : Segmenter) (k : Nat) : List Tok → Option (Words × String × List Tok)
  | [] => none
  | ts@(t :: rest) => match nounOf S ts with
    | some (n, none, .lit v :: after) => some (n, v, .kw .that :: n.map .word ++ .sub k :: after)
    | _ => (heldFirst S k rest).map fun (n, v, ts) => (n, v, t :: ts)

/-- A question's rule, and the rules of the numbers that it asks after. A number that is all that is asked for is that of
the first thing which its clause names by a value. -/
def Phrasing.rules (p : Phrasing) (seen : Words → Option Verbalization.BReading) (a : Asked) :
    Option (Verbalization.Atom × List Verbalization.Obj) := do
  let head := a.head "are asked for"
  -- a count that a clause makes, as a fact type of its own over what it is said of
  let folds := fun (c : List Tok) => c.any (· matches .kw (.aggOf _))
  let plain := a.clauses.filter (!folds ·)
  let counts : List (Verbalization.Term × Verbalization.Atom × Verbalization.Obj) ←
      (a.clauses.filter folds).zipIdx.mapM fun (c, i) => do
    let c := match c with | .kw .that :: r => r | c => c
    let (v, vk, _) ← nounOf p.S c
    let (n, t) ← a.things.head?
    let held := if n == v && t.sub == vk then heldFirst p.S 99 c else none
    let (n, t, asked, c) := match held with
      | some (n, x, c) => (n, ({ sub := some 99 } : Verbalization.Term), ({ val := some x } : Verbalization.Term), c)
      | none => (n, t, { t with q := .that }, c)
    let h : Verbalization.Atom := ⟨⟨n, [(["stands", "with"], [], v)], ["in", s!"count{i}"]⟩, [t, { sub := vk }]⟩
    let said := Verbalization.atomToks h ++ .kw .iff :: c
    let o ← (Verbalization.parseRaw p.S said).orElse fun _ => Core.Apart.relatively (Core.foldRelative p.S)
      (said.map fun t => if t == .word "and" then .kw .andKw else t)
    let .agg j h v f x as := p.b.clauses o | none
    some (asked, h, Verbalization.Obj.agg j h v f x as)
  let said := counts.map fun (x, h, _) =>
    Verbalization.atomToks { h with ts := x :: h.ts.tail.map fun t => { t with q := .that } }
  let os ← p.saying head (counts.map (·.2.1.r)) (plain ++ said)
  some (head, counts.flatMap (fun (_, h, o) => [.factType h.r true, o] ++ p.zeros seen o plain) ++ .factType head.r true :: os)

/-- The query of a question, whether it asks if there is one, and whether a number in it is of what is known alone: a count
of facts of which the store may lack some, its own or that of a fact type it asks. -/
def Phrasing.question (p : Phrasing) (value : Words → Bool) (seen : Words → Option Verbalization.BReading)
    (opened least : List String) (raw : List Raw) : Option (Core.Ask.Query × Bool × Bool) :=
  (raw :: (Core.Adjective.moved p.bound raw).toList).findSome? fun raw => [true, false].findSome? fun every => do
    let a ← askedOf p.S every raw
    let (h, os) ← p.rules seen a
    let c ← os.foldlM (·.with ·) ({ sp := p.b.sp, value, res := p.res } : Compiling)
    let of := fun (ks : List String) (r : Verbalization.BReading) => (p.res r).any (ks.contains ·.1)
    let known := os.any fun o => match Core.Zeros.tallyOf o with
      | some t => t.clauses.any (of opened ·.2.r)
      | none => ((Core.Zeros.reads o).map (·.2)).any (·.any (of least))
    some (← c.base.lookup (← c.made.lookup h.r), a.whether, known)

/-- What questions are read by: the declarations as sentences are read by them, the value types, the values that are
possible, how what there is of a type is said (Core.Zeros.seenBy), and the fact types of which the store may lack facts,
with those among them that say a count; the types whose instances are filed, which those of a value type are where it is
independent alone; and the subtypes whose every instance a rule says (Core.Bootstrap.definedOf), which nobody enters. -/
structure Asking where
  p : Phrasing
  stated : Core.Reader
  value : List Words
  possible : List (Words × List String)
  seen : Words → Option Verbalization.BReading
  opened : List String
  least : List String
  filed : Words → Bool
  derived : List Words

def Asking.of (p : Phrasing) (objs : List Verbalization.Obj) (opened least : List String)
    (independent derived : List Words) : Asking where
  p
  opened
  least
  derived
  filed := fun n => independent.contains n ||
    !Core.Join.valueIn (Core.Join.subPairs objs) (Core.valueNouns objs).contains n
  stated := .of (Core.namedOf objs) (Core.altsOf objs) (Core.subtypePairs objs)
  value := Core.valueNouns objs
  seen := Core.Zeros.seenBy (Core.valueNouns objs).contains objs
  possible := objs.filterMap fun | .values n vs => some (n, vs) | _ => none

/-- What a question comes to: a query, and whether it asks if there is anything; or what is said to it at once. -/
inductive Reply where
  | ask (q : Core.Ask.Query) (whether known : Bool)
  | say (lines : List String)
  | none (why : String)

/-- The object types that tokens name, and the words between them. -/
partial def named (S : Segmenter) : List Tok → List Words × List String
  | [] => ([], [])
  | ts@(t :: rest) => match nounOf S ts with
    | some (n, _, rest) => let (ns, ws) := named S rest; (n :: ns, ws)
    | none => let (ns, ws) := named S rest
      (ns, match t with | .word w => if w == "what" then ws else w :: ws | _ => ws)

/-- The readings that say something of the things that a clause names, in words that readings say. The clause puts them
together in another way. -/
def Asking.meant (a : Asking) (c : List Tok) : List String :=
  let (ns, ws) := named a.p.S c
  let words := a.p.facts.flatMap (·.words)
  if ns.isEmpty || !ws.all words.contains then [] else
    (a.p.facts.filter fun r => (Core.Join.nounsOf r).length == ns.length && (Core.Join.nounsOf r).isPerm ns).map
      fun r => " ".intercalate r.words

/-- Why tokens say nothing that is declared: the readings that they may mean, or that no fact type reads them. -/
def Asking.unread (a : Asking) (c : List Tok) : String :=
  match (a.meant c).eraseDups with
  | [] => s!"no fact type reads “{" ".intercalate (c.filterMap sayTok)}”"
  | rs => s!"the reading is: {"; ".intercalate rs}"
where
  sayTok : Tok → Option String
    | .word w => some w
    | .lit v => some s!"'{v}'"
    | .sub n => if n > 50 then none else some (toString n)
    | .kw .someKw => some "some"
    | .kw .notTrue => some "it is not true that"
    | _ => none

/-- The facts that an instance is of a type, each named as it is said of it. -/
def instanceFacts (said : List (String × Words)) (key : String := "ObjectTypeInstanceIsInstanceOfObjectType") :
    List Core.Fact := said.map fun (v, n) => (key, [v, " ".intercalate n])

/-- Who the facts of the readings say their players are, beyond what the roles of their fact types say. An inherited role
alone files its declared player, so the speaker's more specific type is kept too, with the same permutation as its value
(Core.Subjects.members); its supertypes follow from it. The filing governs which positions name entities, and a type of
plain values files none. Who is of a subtype whose every instance a rule says is the rule's to say, so nobody is filed
as one: how many facts name one so is said. -/
def specificFacts (objs : List Obj) (fl : Core.Serve.Filing) (players : Std.HashMap String (List Words))
    (plain : List Words) (key : String) (said : List (Core.Fact × List Words)) : List Core.Fact × String :=
  let ruled := Std.HashSet.ofList ((Core.Bootstrap.definedOf objs).map (·.1))
  let named := fun (ok : List Nat → Nat → Words → Bool) => said.flatMap fun (f, ns) =>
    let declared := players.getD f.1 []
    if ns == declared then [] else
      Core.Subjects.members (ok (((fl.lookup f.1).getD []).map (·.1 - 1))) declared ns f.2
  let claims := named fun _ _ n => ruled.contains n
  (instanceFacts (named fun roles i n => roles.contains i && !ruled.contains n && !plain.contains n) key,
    match claims.head? with
    | none => ""
    | some (_, n) => s!"facts said of a subtype whose instances a rule says: {claims.length}, such as of {" ".intercalate n}")

/-- The facts said, each with the players the speaker named. A reference to a Fact Type, or to a subtype of it, may be
said in any of its readings (event): only those typed roles are resolved, and literal text in all others stays. -/
def referring (typed : String → Bool) (event : String → Option String) (said : List (Core.Fact × List Words)) :
    List (Core.Fact × List Words) :=
  said.map fun (f, ns) => ((f.1, f.2.mapIdx fun i v =>
    if (ns[i]?.map fun n => typed (" ".intercalate n)).getD false then (event v).getD v else v), ns)

/-- What is said of the aggregates: how many of so many sentences the schema keeps, of which kinds, and how the rules are
closed with them. -/
def aggregateReport (sentences : Nat) (sch : Core.CSchema) : String :=
  let heads := sch.aggs.map (·.head)
  let denied := sch.rules.countP fun r => r.legs.any fun l => l.neg && heads.contains l.ft
  let folds := sch.aggs.filter (!·.op.single)
  let of := fun (op : Core.Agg.AggOp) => sch.aggs.countP (·.op == op)
  s!"values a rule calculates by a function its predicate carries: {sch.aggs.length - folds.length}\n" ++
    s!"aggregates: {folds.length} of {sentences} aggregate sentences, {of .count} counts and {of .sum} sums, " ++
    s!"{of .avg} averages, {of .max} greatest and {of .min} least, {folds.countP (·.nkey == 1)} grouped by one value; " ++
    s!"the rules and aggregates closed in {(Core.strata sch.lv).length} strata; {denied} rules deny an aggregate's fact type"

/-- The name of each fact type's table, by the fact type's own. -/
def pascalNames (nm : Core.Named) (ds : List Verbalization.BReading) : Std.HashMap String String := Id.run do
  let mut m : Std.HashMap String String := {}
  let mut seen : Std.HashSet Verbalization.BReading := {}
  let mut i := 0
  for r in ds do
    if !seen.contains r then
      seen := seen.insert r
      m := m.insert (Core.nameAt nm r i) (Core.pascalOf r)
    i := i + 1
  return m

/-- The fact that a sentence says, as a compile reads it (Core.instanceOfIn_eq): the name of its fact type, and its
values in the order of its roles; and who it says they are, where it names one by a type below that of its role
(Core.Subjects.members). A number is a value with or without quotes, and `Person 'ann' exists` says that there is one. -/
def Asking.fact (a : Asking) (raw : List Raw) : Except String (Core.Fact × List Core.Fact) :=
  let raw : List Raw := raw.map fun
    | .w s => if isNumeral s then .lit s else .w s
    | r => r
  match raw.reverse with
  | .w "exists" :: .lit v :: type =>
    let n := type.reverse.filterMap fun | .w s => some s | _ => none
    if a.derived.contains n then .error (enteredNot n v)
    else if n.length == type.length && a.p.S.nounOK n then
      .ok (("ObjectTypeInstanceIsInstanceOfObjectType", [v, " ".intercalate n]), [])
    else .error s!"no object type is named {" ".intercalate n}"
  | _ =>
    let said := (parseSentence a.p.S (tokens raw)).toList.map a.p.b.clauses ++ (a.p.fact raw).getD []
    match said.findSome? (Core.instanceOfIn a.stated) with
    | some (f, ns) =>
      let declared := ((a.stated.ds.list.find? (·.2 == f.1)).map fun x => Core.Join.nounsOf x.1).getD ns
      let who := Core.Subjects.members (fun _ => a.filed) declared ns f.2
      match who.find? (a.derived.contains ·.2) with
      | some (v, n) => .error (enteredNot n v)
      | none => .ok (f, instanceFacts who)
    | none => .error (a.unread (tokens raw))
where
  enteredNot (n : Words) (v : String) : String :=
    s!"a rule says who each {" ".intercalate n} is, and nobody is entered as one: say {
      " ".intercalate ((a.p.b.sp.lookup n).getD n)} '{v}'"

/-- A question answered from the readings: its query, a type's possible values, the readings that it may mean, or the
clause that no fact type reads. -/
def Asking.reply (a : Asking) (raw : List Raw) : Reply :=
  let words := raw.filterMap fun | .w s => some s | _ => none
  let type := words.dropLast
  if words.length == raw.length && words.getLast? == some "values" && a.p.S.nounOK type then
    match a.possible.lookup type with
    | some vs => .say vs
    | none => .none s!"No values of {" ".intercalate type} are given"
  else match a.p.question a.value.contains a.seen a.opened a.least raw with
    | some (q, w, known) =>
      if q.depth ≤ 12 then .ask q w known else .none "the question joins more facts than one query can: ask it in parts"
    | none =>
      let clauses := ((askedOf a.p.S true raw).map (·.clauses)).getD [numbers (toks { start := false, ruled := true } raw)]
      let things := ((askedOf a.p.S true raw).map (·.things)).getD []
      let bad := (clauses.find? fun c => (a.p.rules a.seen { clauses := [c], things, whether := false }).isNone).getD
        (clauses.headD [])
      .none (a.unread bad)

/-- How often what a sentence is read as is read as another in turn: as often as a list of clauses has clauses. -/
def wordingDepth : Nat := 8

/-- The sentences read and what they say, without some of them. What another sentence says too stays. -/
def without (gone said : Array (String × Obj)) (objs : Array Obj) : Array (String × Obj) × Array Obj :=
  if gone.isEmpty then (said, objs) else
  let said := said.filter (!gone.contains ·)
  (said, objs.filter fun o => !gone.any (·.2 == o) || said.any (·.2 == o))

/-- What reading sentences in other words changes: the sentences read so, each with its derivation mark and what it says,
those that no longer say what they were read as, and those nothing reads. -/
structure Reworded where
  read : Array (String × String × List Obj) := #[]
  withdrawn : Array (String × Obj) := #[]
  unread : Array (String × String × List Tok) := #[]

/-- The fact types' sentences that are written as no declaration is, or that say the words of a form, read as constraints
in other words by the other declarations. One read so declares nothing, nor does one written as no declaration is. -/
def reworded (S : Segmenter) (w : Wordings) (said : Array (String × Obj)) (objs : Array Obj) : Reworded := Id.run do
  let doubted := said.filter fun (s, o) =>
    let (m, raw) := body (semiBase s)
    Phrasing.doubts w.others raw o && w.declaration m raw == [(m, raw)]
  if doubted.isEmpty then return {}
  let p := Phrasing.of S w.others (objs.toList.filter fun o => !doubted.any (·.2 == o))
  let mut out : Reworded := {}
  for (s, o) in doubted do
    let (m, raw) := body (semiBase s)
    match (p.under m).read wordingDepth raw with
    | some os => out := { out with read := out.read.push (s, m, os), withdrawn := out.withdrawn.push (s, o) }
    | none => unless plainly raw do
      out := { out with unread := out.unread.push (s, m, tokens raw), withdrawn := out.withdrawn.push (s, o) }
  return out

/-- A sentence in other words, or else by what is filed: `if some Member is a Patron then ...` is the constraint on each
Patron that its form says, and a rule on what is filed where no form says it. -/
def Phrasing.otherwise (p : Phrasing) (raw : List Raw) : Option (List Obj) :=
  ({ p with b := { p.b with filed := false } }.read wordingDepth raw).orElse fun _ => p.read wordingDepth raw

/-- The constraints, rules and facts that say a fact type no sentence declares, and the sentences nothing has read, read in
other words where they say declared ones. -/
def Phrasing.again (p : Phrasing) (said : Array (String × Obj)) (unread : Array (String × String × List Tok)) :
    Reworded := Id.run do
  let mut out : Reworded := {}
  for (s, o) in said do
    if claims o && !{ p.b with filed := false }.says o then
      let (m, raw) := body (semiBase s)
      if let some os := (p.under m).otherwise raw then
        out := { out with read := out.read.push (s, m, os), withdrawn := out.withdrawn.push (s, o) }
    if let .fact r _ := o then if (p.res r).isNone then
      if let some os := (p.exists o).orElse fun _ => p.fact (body (semiBase s)).2 then
        out := { out with read := out.read.push (s, "", os), withdrawn := out.withdrawn.push (s, o) }
  for (s, m, ts) in unread do
    match (p.under m).otherwise (body (semiBase s)).2 with
    | some os => out := { out with read := out.read.push (s, m, os) }
    | none => out := { out with unread := out.unread.push (s, m, ts) }
  return out

/-- The sentences that say a fact no declared fact type takes. -/
def unplaced (said : Array (String × Obj)) (unread : List Obj) : Array (String × String) :=
  if unread.isEmpty then #[] else said.filterMap fun (s, o) => match o with
    | .fact .. => if unread.contains o then some ("is not read", s) else none
    | _ => none

/-- What the subtype definitions say besides that each subtype is one. -/
structure Definitions where
  /-- Each definition's sentence with the rule it says. -/
  rules : Array (String × Obj) := #[]
  /-- Those rules, their fact types and what else fills them. -/
  objs : Array Obj := #[]
  refused : Array (String × String × List Tok) := #[]

/-- Who the instances of each defined subtype are: the rule its definition says of its supertype's
(Core.InFull.definedRule), whose fact type and what else fills it are declared with it (Core.InFull.memberObjs), over
the sentences read and the objects they give; and the subtypes that a list alone declares (Core.Subjects.listed). -/
def definitionsOf (S : Segmenter) (sents : List (String × String × List Tok)) (objs : List Obj) : Definitions := Id.run do
  let mut out : Definitions := {}
  let mut members : Array Core.InFull.Said := #[]
  for (s, m, ts) in sents do
    unless markedDerived m && (Verbalization.definedSubtypeOf S ts).isSome && (parseSentence S ts).isNone do continue
    if let some (a, b, _) := Verbalization.definedSubtype ts then members := members.push ⟨a, b, m.startsWith "+"⟩
    if let some r := Core.InFull.definedRule ts then
      match ((parseSentence S r).orElse fun _ => Core.Apart.relatively (Core.compared S) r).orElse fun _ =>
          Core.Apart.relatively (Verbalization.relative S) r with
      | some o => out := { out with rules := out.rules.push (s, o), objs := out.objs.push o }
      | none => out := { out with refused := out.refused.push (s, "", r) }
  return { out with
    objs := out.objs ++ (Core.InFull.memberObjs (Core.Join.subPairs (objs ++ out.objs.toList)) members.toList).toArray ++
      (Core.Subjects.listed objs).toArray }

/-- The rules of the fact types that may be stated, each with its sentence: whether a Proposition of it is held, what the store
holds against it at a role, and what answers one that asks (Core.Stated). -/
def statedBy (objs : List Obj) : Array (String × Obj) :=
  let values := Core.valueNouns objs
  (Core.Stated.rulesOf (values.contains ·) (Core.Stated.statable (Core.namedOf objs) (Core.altsOf objs) objs)).toArray

/-- What the sentences say with those rules beside it, and each "some" an instance of its own (Core.Apart): the tally, the
sentences with their objects, and the objects. -/
def withStated (ok : Std.HashMap String (Nat × String)) (said : Array (String × Obj)) (objs : Array Obj) :
    Std.HashMap String (Nat × String) × Array (String × Obj) × Array Obj :=
  let stated := statedBy objs.toList
  (stated.foldl (fun ok (s, o) => bump ok (kind o) s) ok,
    (said ++ stated).map fun x => (x.1, Core.Apart.apart x.2), (objs ++ stated.map (·.2)).map Core.Apart.apart)

/-- The roles of the declared readings by the object type that plays each. -/
def playing (ds : List Verbalization.BReading) : Std.HashMap Words (List (Verbalization.BReading × Nat)) :=
  Core.byKey (fun p : Words × Verbalization.BReading × Nat => p.1)
    (ds.flatMap fun r => (Core.Counts.rolesOf r).map fun j => (Core.Join.nounAt r j, r, j)) |>.map fun _ ps => ps.map (·.2)

/-- What a data type, or the possible values, of a value type say beside the sentence: that each value at a role that it
or a subtype plays is a constant of the data type (Core.Bounds.typed), and that whoever it identifies is one of its
values. -/
def valued (sp refs : List (Words × Words)) (at_ : Std.HashMap Words (List (Verbalization.BReading × Nat)))
    (told : List Words) : Obj → List Obj
  | .dataType n t =>
    if (Core.DataTypes.shapeOf t).isNone then [] else
    let tops := n :: Core.InFull.identifies refs n
    (at_.toList.filter fun (m, _) => tops.any (Core.Join.isSubOf sp sp.length m)).mergeSort (fun a b => a.1 ≤ b.1)
      |>.flatMap fun (_, rs) => rs.flatMap (Core.Bounds.typed t)
  | .values n vs => (Core.InFull.identifies refs n).filterMap fun e => if told.contains e then none else some (.values e vs)
  | _ => []

/-- What the clauses of the sentences say: facts, or a function that the readings give a fact type. -/
def testedBy (sp : List (Words × Words)) (objs : List Obj) : Core.Tested.Known :=
  let nm := Core.namedOf objs
  let as := Core.altsOf objs
  let dk := Core.declsIn nm objs
  let cs := Core.calcSaidD nm (objs.flatMap (Core.ucOfD nm as)) objs
  let res := Core.resolveIn nm as
  { sp, res, applied := fun c => (Core.callIn sp res cs.vals.contains cs.fns c).map (·.result)
    derived := Core.derivedOnlyD nm as dk }

/-- The sentences as they are tested: a constraint said of a subtype about what its supertype does is a test of its own
(Core.Subjects.restated), an acyclic ring constraint is one over the pairs its facts lead between, a derived
fact type beside its own, at most one of several facts is that no two of them hold (Core.Cycles.restated), and how often
an object plays a role is a bound on a count, a derived fact type too (Core.Counts.restated). A constraint that applies a
function is that nothing is found where its clauses hold at once (Core.Tested), and a value type's data type is a test of
each role (valued). A count is beside that a rule that gives 0 to whoever there is nothing to count of (Core.Zeros). -/
structure Restated where
  said : Array (String × Obj)
  objs : Array Obj
  ds : List Verbalization.BReading

def Restated.of (b : Binding) (said : Array (String × Obj)) (objs : Array Obj) : Restated :=
  let res := Core.resolveIn (Core.namedOf objs.toList) (Core.altsOf objs.toList)
  let known := fun r => (res r).isSome
  let given := (Core.Cycles.traversals res objs.toList ++ Core.Counts.allGiven known objs.toList).filter (!objs.contains ·)
  let sp := Core.Join.subPairs objs.toList
  let refs := Core.InFull.refsOf objs.toList
  let filled := Std.HashSet.ofList (objs.toList.filterMap fun
    | .factType r true | .readings r _ true => some r
    | _ => none)
  let inFull := Core.Subjects.clauses sp res filled.contains
  let clauses := fun (o : Obj) => ((Core.Subjects.restated sp refs res (inFull o)).flatMap (Core.Cycles.restated res)).flatMap
    (Core.Counts.restated known)
  let values := Core.valueNouns objs.toList
  let tested := testedBy sp objs.toList
  let typed := valued sp refs (playing ((Core.declared objs.toList).filter fun r => (tested.applied (false, ⟨r, []⟩)).isNone))
    (objs.toList.filterMap fun | .values n _ => some n | _ => none)
  let restated := fun (o : Obj) => ((clauses o).flatMap fun o => (Core.Tested.restated tested o).1 ++ typed o).toArray
  let found := fun (o : Obj) => (clauses o).flatMap fun o => (Core.Tested.restated tested o).2
  let given := given ++ ((objs.toList.flatMap found).filter Core.Tested.declares).filter (!objs.contains ·)
  let seen := Core.Zeros.seenBy (Core.Join.valueIn sp values.contains) objs.toList
  let zeros := fun (o : Obj) => ((Core.Zeros.tallyOf o).map (·.zero known seen)).getD []
  -- the fact types of a count and of what is found are declared with them, and their rules are the sentence's
  let zero := fun (o : Obj) => (zeros o).getLast?.toArray ++ ((found o).filter (!Core.Tested.declares ·)).toArray
  let given := given ++ ((objs.toList.flatMap fun o => (zeros o).dropLast) ++
    Core.Zeros.populations (fun r => (res r).map (·.1)) seen (objs.toList.filterMap Core.Zeros.tallyOf) objs.toList).filter
      (!objs.contains ·)
  { said := said.flatMap fun (s, o) => let o := b.read o; (restated o ++ zero o).map (s, ·)
    objs := objs.flatMap (fun o => restated o ++ zero o) ++ given.toArray
    ds := b.ds ++ Core.declared given }

/-- Whether a sentence applies a function and nothing calculates with it: a join finds no facts of it. A uniqueness of
the function's own fact type says which of its roles it answers. -/
def uncalculated (applies : Bool × Verbalization.Atom → Bool) (o : Obj) (g : Core.CSchema) : Bool :=
  g.aggs.isEmpty && g.ucs.isEmpty && (Core.sentenceAtoms o).any fun a => applies (false, a)

/-- The constraints and rules that hold less than they say, each under what it comes to: one that gives the schema
nothing and asks nothing of the instances of a type either, one that applies a function which nothing calculates
(applies), a rule the schema S leaves out, and one that says more than it gives. A rule or a test with a value that no
fact it asks for names gives nothing (Core.derive_unbound). D is the schema of the obligations. -/
def heldShort (objs : List Obj) (sh : List String) (S D : Core.CSchema) (over : Core.Bootstrap.Participation)
    (applies : Bool × Verbalization.Atom → Bool)
    (claimed : List ((String × Obj) × Core.CSchema)) : Array (String × String) :=
  let rules := Core.byKey Core.Join.JRule.head S.rules
  let filed := Core.Bootstrap.withFiled objs (D, sh) over (claimed.map fun ((_, o), _) =>
    (match o with | .deontic _ o => o | o => o, { ucs := [], mcs := [], rules := [] }))
  let asks := fun (g : Core.CSchema) => { g with tests := g.tests.filter Core.bound }
  ((claimed.zip filed).filterMap fun (((s, o), g), f) =>
    let idle := (g.rules ++ g.tests ++ f.tests).any (!Core.bound ·)
    let (g, f) := (asks g, asks f)
    if !(Core.Contribution.gives g || Core.Contribution.gives f) || uncalculated applies o g then some ("holds nothing", s)
    else if Core.Contribution.leftOut (fun r => Core.bound r && (rules.getD r.head []).contains r) S.aggs.contains g then
      some ("derives nothing", s)
    else if Core.Contribution.partly o || idle then some ("holds in part", s)
    else none).toArray

/-- The compound reference schemes (CENSUS_DUMP=compound), each with its parts and the sentences it abbreviates. -/
def compoundLines (objs : List Obj) : List String := objs.filterMap fun o => match o with
  | .entityType n m =>
    let cs := Core.refParts m
    if cs.isEmpty then none else
      let imp := Core.compoundOf objs o
      let ambiguous := (cs.mapM (Core.partReading (Core.declared objs) n)).isNone
      let gives := if ambiguous then "ambiguous"
        else s!"{imp.length} implied, {(imp.filter (!objs.contains ·)).length} unsaid"
      some s!"COMPOUND\t{" ".intercalate n}\t{cs.map (" ".intercalate ·)}\t{gives}"
  | _ => none

/-- Refuse a compound reference scheme one of whose parts more than one declared reading gives and no sentence settles
(Core.unsettledParts): it maps to no table. -/
def refuseUnsettled (objs : List Obj) : IO Unit := do
  let name := fun ws : Words => " ".intercalate ws
  let open_ := objs.flatMap fun o => match o with
    | .entityType n m => if (Core.refParts m).isEmpty then [] else (Core.unsettledParts objs o).map fun (c, rs) =>
      s!"{name n} is identified by its {" and its ".intercalate ((Core.refParts m).map name)}, and " ++
        s!"{rs.length} fact types say its {name c}: {"; ".intercalate (rs.map fun r => name r.words)}."
    | _ => []
  if !open_.isEmpty then
    throw <| IO.userError <| "These sentences do not say which facts identify an instance. Say it with `For each … and …, " ++
      "at most one …`, or say two readings of one fact type in one sentence, `/` between them:\n" ++ "\n".intercalate open_

/-- Sentences with those that they abbreviate, and how many a compound reference scheme or an objectification implies. -/
structure SaidWhole where
  said : Array (String × Obj)
  objs : Array Obj
  implied : Nat

/-- What some sentences abbreviate is said beside them. A sentence about exclusive subtypes declares them, and says of
each instance that it is at most one. A compound reference scheme is read as the sentences that it abbreviates, those
that the corpus does not say added after every other. And so is an objectification, as the links between a fact that is a
thing and the players of its roles (Core.Nested), each said by the objectification's sentence. What is implied is said by
its canonical reading, so that a violation of it is answered with a sentence (Definition 5). -/
def SaidWhole.of (said : Array (String × Obj)) (objs : Array Obj) : SaidWhole := Id.run do
  let exclusive := said.filterMap fun (s, o) => (Core.Wording.exclusion o).map (s, ·)
  let mut said := said ++ exclusive
  let before := objs ++ exclusive.map (·.2)
  let mut objs := (Core.withCompounds before.toList).toArray
  for (s, o) in said do
    if let .objectifies n r := o then
      let links := Core.Nested.linkObjs [(r, n)] objs.toList
      said := said ++ links.toArray.map (s, ·)
      objs := objs ++ links.toArray
  let implied := objs.extract before.size objs.size
  return { objs, implied := implied.size, said := said ++ implied.map fun o =>
    (((Core.Join.sentenceText (Verbalization.verbalize o)).dropEnd 1).toString, o) }

/-- The relational schema of the readings asked about (CENSUS_SCHEMA): those of the last package or folder named. Their
sentences without effect come first, then the statements in the dialect named, then what the tables do not hold. -/
def schemaReport (path : String) (args : List String) (files : Array System.FilePath) (said : List (String × Obj))
    (objs : List Obj) (facts : List Core.Fact) (nm : Core.Named) (M : Core.TableView.Map)
    (unheld : List (String × String)) (claimed : List ((String × Obj) × Core.CSchema)) : IO UInt32 := do
  let dialect := (← IO.getEnv "CENSUS_DIALECT").getD ""
  let some T := Core.TableView.Types.of objs facts dialect
    | IO.eprintln (s!"The readings say no types for the SQL dialect '{dialect}'. They say them for " ++
        ", ".intercalate ((facts.filterMap fun f => match f with
          | ("SQLDialectMapsSQLValueTypeToSQLType", d :: _) => some d
          | _ => none).eraseDups) ++ ".")
      return 1
  let home := (args.getLast?.map normPath).getD ""
  let mut asked : Std.HashSet String := {}
  for f in files do
    if (normPath f.toString).startsWith home then
      for s in sentences (← IO.FS.readFile f) do asked := asked.insert s
  let mine := (said.filter fun x => asked.contains x.1).map Prod.snd
  let keyed := (Core.declared mine).filterMap fun r => (Core.ftKeyIn nm r).map (·, r)
  let keys : Std.HashSet String := keyed.foldl (fun h x => h.insert x.1) {}
  let nouns := mine.filterMap fun o => match o with | .entityType n _ => some (M.top n) | _ => none
  let M := { M with fts := M.fts.filter fun x => keys.contains x.1, extra := M.extra.filter nouns.contains }
  let names := M.objects
  let own := fun k => if names.contains k then ((keyed.lookup k).map Core.pascalOf).getD k else k
  let without := (unheld.filter fun x => asked.contains x.2).map fun (k, s) => s!"-- This sentence {k}: {s}"
  let claims := (claimed.filter fun x => asked.contains x.1.1).map fun ((s, o), c) => (s, o, c)
  IO.FS.writeFile path ("\n".intercalate (without ++ Core.TableView.text T { M with own } claims) ++ "\n")
  return 0

/-- What Rmap makes of the fact types (Halpin's default grouping), with the 1:1 binaries, the subtypes with a scheme of
their own and the uniqueness constraints over fact types of three roles or more, which Halpin's rule holds to span all
the roles of their fact type but at most one. -/
def rmapReport (dump : Option String) (mark : String → IO Unit) (objs : List Obj) (M : Core.TableView.Map)
    (F : List (Words × String)) (sps : List (Words × Words)) : IO Unit := do
  let { top, group := g, keys := U, mandatory := Mn, fts, extra := refs, .. } := M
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
  let ets := Core.schemedTypesOf objs
  let seps := (Core.subtypePairs objs).map (·.1) |>.eraseDups |>.filter ets.contains
  IO.println (s!"Rmap, Halpin's default grouping of {fts.length} fact types: {objTabs.length} grouped into " ++
    s!"{tabs.size} object types' tables ({(objTabs.filter (·.2 == 1)).length} unary, " ++
    s!"{(objTabs.filter (·.2 == 2)).length} binary); {own.length} separate tables, {keyed.length} keyed by a " ++
    s!"uniqueness and {own.length - keyed.length} by all their roles; {refs.length} reference tables")
  mark "Rmap"
  IO.println (s!"1:1 binaries: {oneOne.length}; on the side of the only one with another functional role " ++
    s!"{(cases.filter (· == 0)).length}, of the only mandatory role {(cases.filter (· == 1)).length}, the first " ++
    s!"role {(cases.filter (· == 3)).length}, a separate table {(cases.filter (· == 2)).length}")
  IO.println (s!"subtypes with a reference scheme of their own, each its own table: {seps.length}; " ++
    s!"absorbed subtypes whose chain does not end, in no top supertype's table: {open_.length}")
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

/-- What reads a sentence's clauses in full (Core.InFull.raise): the declared readings that bind a clause's adjectives
(Binding.clauses), the subtype pairs, the reference modes and the resolver, each made once. -/
structure FullReading where
  binding : Binding
  sp : List (Verbalization.Words × Verbalization.Words)
  refs : List (Verbalization.Words × Verbalization.Words)
  res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))

def FullReading.of (ds : List Verbalization.BReading) (objs : List Obj) : FullReading :=
  let sp := Core.Join.subPairs objs
  { binding := .of ds sp, sp, refs := Core.InFull.refsOf objs
    res := Core.resolveIn (Core.namedOf objs) (Core.altsOf objs) }

def FullReading.read (f : FullReading) (o : Obj) : Obj := Core.InFull.raise f.sp f.refs f.res (f.binding.clauses o)

/-- The readings of each sentence with a clause read in full, as they are said and as they are read. -/
def FullReading.changes (f : FullReading) (objs : List Obj) : List String := objs.filterMap fun o =>
  let words := fun o => (Core.sentenceAtoms o).map fun a => " ".intercalate a.r.words
  let o' := f.read o
  if o' != o then some s!"{words o}\t{words o'}" else none

/-- The Domain a sentence names where it says `Domain 'X' has Description '…'` or `Domain 'X' has Access '…'`. -/
def domainOf (s : String) : Option String :=
  if s.startsWith "Domain '" then
    let rest := (s.drop 8).toString
    let name := (rest.takeWhile (· != '\'')).toString
    let after := (rest.drop (name.length + 1)).toString
    if after.startsWith " has Description '" || after.startsWith " has Access '" then some name else none
  else none

/-- The text that a host serves an app over: lambda/base, which AREST_BASE names, by default where it stands in this
repository, and the driver of the store, which AREST_DRIVER names, by default SQLite's, which stands beside it. -/
def baseText : IO String := do
  let here := (← IO.appPath).parent.getD "."
  let base : System.FilePath := (← IO.getEnv "AREST_BASE").getD (here / "../../../../../lambda/base").toString
  let driver := ((← IO.getEnv "AREST_DRIVER").map System.FilePath.mk).getD (base.parent.getD "." / "sqlite")
  return (← IO.FS.readFile base) ++ "\n" ++ (← IO.FS.readFile driver)

/-- That text as it is read (Core.baseOf), once in a run. -/
initialize baseRead : IO.Ref (Option (Task (Except String (List Text.Stmt × Mu.Defs)))) ← IO.mkRef none

/-- Whether definitions are admitted over lambda/base and the store's driver (Core.admittedOver), found out beside what
goes on. SQLite's driver is held to what it is proved of, and another is its host's. -/
def admission (ds : List (String × V)) : IO (Task (Except String Unit)) := do
  let base ← match ← baseRead.get with
    | some t => pure t
    | none => do
      let text ← baseText
      let t := Task.spawn fun _ => Core.baseOf text
      baseRead.set (some t)
      pure t
  let driver := if (← IO.getEnv "AREST_DRIVER").isSome then [] else Core.Sql.driver
  return Task.spawn fun _ => match base.get with
    | .ok (bs, base) => (Core.admittedOver driver bs base ds).map fun _ => ()
    | .error why => .error why

/-- What a compile reads, in one number: lambda/base with the driver of the store, and each file by its name and its bytes. -/
def inputsOf (files : List String) : IO String := do
  let mut h := hash (← baseText)
  for f in files do h := mixHash (mixHash h (hash f)) (hash (← IO.FS.readBinFile f))
  return toString h

/-- One number for the first bytes of a text, its blocks numbered beside one another. -/
def digestTo (bytes : ByteArray) (to : Nat) : String :=
  let block := 16777216
  let parts := (List.range ((to + block - 1) / block)).map fun i =>
    Task.spawn fun _ => hash (bytes.extract (i * block) (min to ((i + 1) * block)))
  toString (parts.foldl (fun h t => mixHash h t.get) (hash to))

/-- The digest of a file's bytes, as an account of a compile holds it. -/
def digestOf (file : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile file
  return digestTo bytes bytes.size

/-- The digest of a program: where its loose facts stand, the digest of what is before them, and that of those. -/
def programDigest (bytes : ByteArray) (loose : Nat) : String :=
  let rest := bytes.extract loose bytes.size
  s!"{loose} {digestTo bytes loose} {digestTo rest rest.size}"

/-- What a compile leaves of itself for the next (app.lam.said): its own fields, on a line of their own, and its lists,
each a line that is read where the list is asked for. An account written on one line has its lists among its fields. -/
structure Account where
  fields : Lean.Json
  lists : List (String × String) := []

def Account.field (a : Account) (k : String) : Option String := (a.fields.getObjValAs? String k).toOption

def Account.rows (α : Type) [Lean.FromJson α] (a : Account) (k : String) : Except String (List α) :=
  match a.lists.lookup k with
  | some text => do Lean.fromJson? (← Lean.Json.parse text)
  | none => a.fields.getObjValAs? _ k

/-- The facts of one of its lists. -/
def Account.facts (a : Account) (k : String) : Except String (List Core.Fact) := do
  return (← a.rows (List String) k).filterMap fun | k :: vs => some (k, vs) | [] => none

/-- The facts the readings said: those no definition was made from (Core.Loose), where it tells them apart, and the
others. -/
def Account.said (a : Account) : Except String (List Core.Fact) := do
  return (← a.facts "said") ++ ((a.facts "loose").toOption.getD [])

/-- The account in a file: its fields, and its lists as far down as those wanted stand. -/
def accountOf (file : System.FilePath) (wanted : List String := []) : IO (Option Account) := do
  unless ← file.pathExists do return none
  let h ← IO.FS.Handle.mk file .read
  let first ← h.getLine
  unless first.endsWith ",\n" do return ((Lean.Json.parse first).toOption.map ({ fields := · }))
  let some fields := (Lean.Json.parse ((first.dropEnd 2).toString ++ "}")).toOption | return none
  let mut lists : List (String × String) := []
  let mut line := " "
  while !line.isEmpty && !wanted.all fun k => (lists.lookup k).isSome do
    line ← h.getLine
    unless line.isEmpty do
      let text := (line.dropEndWhile (· == '\n')).toString
      let name := ((text.drop 1).takeWhile (· != '"')).toString
      lists := (name, ((text.drop (name.length + 3)).dropEnd 1).toString) :: lists
  return some { fields, lists }

/-- An account written: its fields, and each list as its text, with what follows them of another as it stands. -/
def writeAccount (file : System.FilePath) (fields : List (String × Lean.Json)) (lists : List (String × String))
    (rest : Option ByteArray := none) : IO Unit :=
  IO.FS.withFile file .write fun h => do
    h.putStr (((Lean.Json.mkObj fields).compress.dropEnd 1).toString)
    for (k, text) in lists do
      h.putStr ",\n\""; h.putStr k; h.putStr "\":"; h.putStr text
    match rest with
    | some lists => h.putStr ",\n"; h.write lists
    | none => h.putStr "}\n"

/-- The text of a list of facts in an account. -/
def factsText (ps : List Core.Fact) : String := (Lean.toJson (ps.map fun f => f.1 :: f.2)).compress

/-- Emit the same shared DEF notation for the complete application and for
the read-only verbs recovered from the stored declarations: what Core.serve gives for them over lambda/base, a line
each, so that what is printed is served as Core.serve_means says, or nothing and why. Answers how many characters it
printed, and how many forms it gave a DEF of their own. -/
def writeDefs (said : List (String × (Unit → V))) (cut : Nat) (put : String → IO Unit)
    (stamp : String → Nat → IO Unit := fun _ _ => pure ()) : IO (Nat × Nat) := do
  -- Core.serve in its two parts: the lines of the definitions are made while these are admitted, and printed after
  let ds := Core.rows cut said
  stamp "the definitions formed and written" ds.length
  let admitted ← admission ds
  let mut length := 0
  -- the lines of some definitions at a time, side by side
  let size := 250
  let lines := (List.range (ds.length / size + 1)).foldl (init := (#[], ds)) fun (ts, ds) _ =>
    let part := ds.take size
    (ts.push (Task.spawn fun _ => String.join (part.map fun d => Text.line d.1 d.2)), ds.drop size)
  IO.ofExcept admitted.get
  for t in lines.1 do
    let t := t.get
    length := length + t.length
    put t
  return (length, ds.length - said.length)

/-- Whether a name is one that a form is given by the hash of what it is. -/
def isForm (n : String) : Bool := n.startsWith "app:f"

/-- The program of the compile before, where what stands in it was written by this compiler over this text of
lambda/base: where its definitions stand, and its bytes. Its index by the items' numbers and by the forms' names is made
while this compile reads. -/
structure Before where
  index : Core.Kept.Index
  bytes : ByteArray
  held : Task (Std.HashMap Nat (Array Nat)) := Task.spawn fun _ => .ofList index.items
  -- the row of each form
  stood : Task (Std.HashMap String Nat) := Task.spawn fun _ =>
    (index.rows.foldl (init := ((Std.HashMap.emptyWithCapacity index.rows.size : Std.HashMap String Nat), 0)) fun (m, i) r =>
      (if isForm r.name then m.insert r.name i else m, i + 1)).1
  -- whether two forms of one hash are in it, which are told apart by the order they are written in
  apart : Task Bool := Task.spawn fun _ => index.rows.any fun r => isForm r.name && r.name.contains '.'

/-- The program of the compile before, from its bytes, where its index says by what it was written, how many of its first
bytes it is of, and their digest. -/
def programBefore (served by_ : String) (program : IO ByteArray) : IO (Option Before) := do
  let file : System.FilePath := served ++ ".kept"
  unless ← file.pathExists do return none
  let index := Core.Kept.Index.read (← IO.FS.readBinFile file)
  let [was, size, digest] := index.mark.splitOn "\t" | return none
  if was != by_ then return none
  let bytes ← program
  let some size := size.toNat? | return none
  if digestTo bytes size != digest then return none
  return some { index, bytes }

/-- What a program is written of: definitions formed now, each with its line's size and the forms it calls, those that
stand in the program before with their rows there, and the index of it all but for its mark. -/
structure Written where
  lines : Array (Task (String × Array (Nat × Array String)))
  /-- how many are said, and how many forms of theirs have a DEF of their own -/
  said : Nat
  forms : Nat
  taken : Array Core.Kept.Row
  index : Nat → Core.Kept.Index

/-- Definitions that are formed together, under one number of all that they are formed from. -/
abbrev Formed := Nat × (Unit → List (String × (Unit → V)))

/-- Things of a kind that definitions are formed from, each once, as these definitions under its number. -/
def formedOf {α : Type} [Hashable α] (kind : String) (definitions : α → List (String × (Unit → V))) (xs : List α) : List Formed :=
  let tag := hash kind
  let ns := (sideBySide 500 (fun part => part.map fun x => ((mixHash tag (hash x)).toNat, x)) xs).flatten
  (ns.foldl (init := (({} : Std.HashSet Nat), (#[] : Array Formed))) fun (seen, out) (n, x) =>
    if seen.contains n then (seen, out) else (seen.insert n, out.push (n, fun _ => definitions x))).2.toList

/-- The program's definitions: those given, and between them those of the items, of which each whose number stands in the
program before is taken from there with the forms it calls (Change.Item), and the others are formed. A form is named by
the hash of what it is, so one that is formed now and stands there under its name is taken from there too, and only the
others are written. Where a definition that is no form would be written as another line than it is taken with, nothing is
taken. -/
def programOf (first last : List (String × (Unit → V))) (items : List Formed) (before : Option Before)
    (cut : Nat) (stamp : String → Nat → IO Unit) : IO (List (String × V) × Option Written) := do
  let held : Std.HashMap Nat (Array Nat) := (before.map (·.held.get)).getD {}
  let (same, fresh) := items.partition fun (k, _) => held.contains k
  let own := fresh.map fun (k, x) => (k, x ())
  let ds := Core.rows cut (first ++ own.flatMap (·.2) ++ last)
  stamp "the definitions formed and written" ds.length
  let others : Std.HashSet String := .ofList ((first ++ last).map (·.1))
  let was := (before.map (·.index.rows)).getD #[]
  -- two forms of one hash are told apart by the order they are written in, so neither is known by its name
  if (ds.any fun d => isForm d.1 && d.1.contains '.') || (before.map (·.apart.get)).getD false then
    if before.isSome then return (ds, none)
  -- where each form stands in the program before
  let stood : Std.HashMap String Nat := (before.map (·.stood.get)).getD {}
  let (again, ds) := ds.partition fun d => isForm d.1 && !others.contains d.1 && stood.contains d.1
  -- the rows of what is formed now, in the order it is written
  let (place, _) := ds.foldl (init := (({} : Std.HashMap String (Nat × V)), 0)) fun (m, i) (n, v) =>
    if others.contains n || !Core.Kept.plain n then (m, i) else (m.insert n (i, v), i + 1)
  let start := again.foldl (fun out (n, _) => match stood[n]? with | some i => out.push i | none => out)
    (same.foldl (fun out (k, _) => out ++ held.getD k #[]) #[])
  let taken := ((Core.Kept.reached was start).toArray.qsort (· < ·)).filterMap fun i => was[i]?.map (i, ·)
  -- a line of the program before for a name that is formed now has to be the one it is given now
  let line := fun (r : Core.Kept.Row) => (before.bind fun b => String.fromUTF8? (b.bytes.extract r.start (r.start + r.length))).getD ""
  let agree := taken.all fun (_, r) => !others.contains r.name && match place[r.name]? with
    | some (_, v) => isForm r.name || line r == Text.line r.name v
    | none => true
  if !agree then return (ds, none)
  let kept := taken.filter fun (_, r) => !place.contains r.name
  let size := 250
  let lines := (List.range (ds.length / size + 1)).foldl (init := (#[], ds)) fun (ts, ds) _ =>
    let part := ds.take size
    (ts.push (Task.spawn fun _ => part.foldl (init := ("", #[])) fun (text, rows) d =>
      let line := Text.line d.1 d.2
      (text ++ line, rows.push (line.utf8ByteSize, Core.Kept.calls d.2))), ds.drop size)
  let index := fun (at_ : Nat) => Id.run do
    -- the rows of what is taken, after those of what is formed
    let mut row : Std.HashMap Nat Nat := {}
    let mut next := place.size
    for (i, r) in taken do
      match place[r.name]? with
      | some (j, _) => row := row.insert i j
      | none =>
        row := row.insert i next
        next := next + 1
    let mut rows : Array Core.Kept.Row := #[]
    let mut at_ := at_
    for ((n, _), (size, calls)) in ds.zip (lines.1.toList.flatMap (·.get.2.toList)) do
      if place.contains n then
        rows := rows.push ⟨n, at_, size, calls.filterMap fun c => match place[c]? with
          | some (j, _) => some j
          | none => (stood[c]?).bind (row[·]?)⟩
      at_ := at_ + size
    for (_, r) in kept do
      rows := rows.push { r with start := at_, calls := r.calls.filterMap (row[·]?) }
      at_ := at_ + r.length
    let now := own.filterMap fun (k, ds) => (ds.mapM fun (d : String × (Unit → V)) => (place[d.1]?).map (·.1)).map fun rs => (k, rs.toArray)
    let still := same.filterMap fun (k, _) => ((held.getD k #[]).mapM (row[·]?)).map (k, ·)
    return { rows, items := now ++ still }
  let said := first.length + last.length + (own.map (·.2.length)).sum + (same.map fun (k, _) => (held.getD k #[]).size).sum
  return (ds, some { lines := lines.1, said, forms := ds.length + kept.size - said, taken := kept.map (·.2), index })

/-- writeDefs for a program whose items may stand in the program before (programOf). Answers besides the index of what was
written. -/
def writeProgram (first last : List (String × (Unit → V))) (items : List Formed) (before : Option Before)
    (cut : Nat) (put : String → IO Unit) (copy : ByteArray → IO Unit) (stamp : String → Nat → IO Unit) :
    IO (Nat × Written × Task Core.Kept.Index) := do
  let (ds, before, w) ← match ← programOf first last items before cut stamp with
    | (ds, some w) => pure (ds, before, w)
    | (_, none) => match ← programOf first last items none cut stamp with
      | (ds, some w) => pure (ds, none, w)
      | (_, none) => throw (IO.userError "a definition is written in two ways")
  -- the definitions are admitted while they are written, and what is written of others is thrown away
  let admitted ← admission ds
  let mut length := 0
  for t in w.lines do
    let (text, _) := t.get
    length := length + text.utf8ByteSize
    put text
  -- what stands side by side in the program before is copied together
  if let some b := before then
    let mut from_ := 0
    let mut to_ := 0
    for r in w.taken do
      if r.start != to_ then
        if from_ < to_ then copy (b.bytes.extract from_ to_)
        from_ := r.start
      to_ := r.start + r.length
      length := length + r.length
    if from_ < to_ then copy (b.bytes.extract from_ to_)
  IO.ofExcept admitted.get
  return (length, w, Task.spawn fun _ => w.index 0)

/-- How many values a form keeps for itself: one left with this many is a DEF of its own (CENSUS_SHARE). -/
def formSize : Nat := 32

/-- The indexes follow the same plans as the parameterized role reads.
This also covers a bound player in a non-leading or absorbed role. -/
private def storeDDL (mapping : Core.Bootstrap.Mapping)
    (fts : List (String × List Verbalization.Words)) (A : Core.Serve.App) : List String :=
  let asked := (Core.Change.asked A).filterMap fun (k, j) => j.map (k, ·)
  let roles := Core.eraseDupsH (asked ++ Core.Serve.reverseRoles A)
  mapping.ddl ++ Core.Serve.navIndexes mapping fts (Core.Serve.eventKeys A.ms) roles

/-- Input bindings are structural observations. A subject column locates
the participant in a stored trigger. A grant, guard and current offer
are still required to turn that information into an executable link. -/
private def inputBindings (m : Core.Bootstrap.Model) (mapping : Core.Bootstrap.Mapping)
    (A : Core.Serve.App) (unresolved : Nat) : Lean.Json :=
  let fts := m.fts
  let step := fun (st : Core.Serve.Step) => Lean.Json.mkObj [
    ("transition", .str st.tr), ("source", .str st.src), ("target", .str st.dst),
    ("trigger", .str st.k), ("subjectPosition", Lean.toJson st.pos),
    ("sqlSubject", Lean.toJson (Core.Serve.triggerColumn mapping fts A.P st))]
  let machine := fun (ms : Core.Serve.Machine) => Lean.Json.mkObj [
    ("objectType", .str ms.ty), ("initial", .str ms.start), ("steps", .arr (ms.steps.toArray.map step))]
  Lean.Json.mkObj [
    ("places", Lean.toJson A.places),
    ("filing", Lean.toJson (Core.Serve.inputFiling m A.places A.ik)),
    ("independent", Lean.toJson (m.independentTypes.map (" ".intercalate ·))),
    ("machines", .arr (A.ms.toArray.map machine)),
    ("unresolvedTransitions", Lean.toJson unresolved)]

def reportProgram (rows : List Core.Fact) (m : Core.Bootstrap.Model) (program : Core.CSchema)
    (extensions : List String) (server : Bool) (writable : Bool := false) : IO UInt32 := do
  let mapping := Core.Serve.shownMap m program
  let whole := Core.Serve.storedMap m program
  let names := m.fts.map Prod.fst
  unless extensions.all names.contains do
    IO.eprintln "undeclared publication or surface relation"
    return 1
  if writable then
    let defs ← IO.ofExcept (Core.Publication.writer rows m program)
    let _ ← writeDefs defs formSize IO.print
    return 0
  let (ms, unresolved) := Core.Serve.inputMachines m program
  if server then
    let keys : Core.Serve.OrientKeys := {}
    let resource := Core.Serve.Commands.resource mapping m.fts ms true false keys.cur []
      (Core.Publication.captions (Core.Publication.speech m)) (design := program.lits ++ m.controls ++ rows)
    let navigate := Core.Serve.navigateWith (Core.SurfacePlan.resolve rows)
    let navigation := [("resource", resource), ("navigate", navigate), ("panes", Core.PaneProgram.verb)]
    let access := Core.Serve.Commands.access mapping m.fts none names keys.inst false m.aliases
    let app := Core.Serve.replayApp m program ms
    let roles := app.roles
    unless app.rolesOk &&
        Core.Subject.readable roles (Core.Sql.placesOf mapping.places) && mapping.places.all Core.Sql.Place.fits do
      IO.eprintln "where a subject plays a role is not certain"
      return 1
    let lists := ("app:lists", Core.Serve.Commands.listed mapping m.fts)
    let defs := (("app:access", access) :: lists :: Core.Serve.recoveredDefs m mapping program roles navigation).map fun (k, f) =>
      (k, fun (_ : Unit) => (if k == "verb:declarations" then Core.Publication.declarations extensions rows else f).toV)
    let defs := defs ++ (Core.Files.placeDefs mapping.places).map fun (k, v) => (k, fun (_ : Unit) => v)
    let _ ← writeDefs defs formSize IO.print
    return 0
  let tables := mapping.tables
  let A := Core.Serve.indexApp m program ms
  let asJson := Lean.Json.mkObj [
    ("rmap", .arr (tables.toArray.map fun (k, cs, ks) =>
      .arr #[.str k, Lean.toJson cs, Lean.toJson ks])),
    ("nav", Lean.toJson (Core.Serve.navRows (mapping.pages m.fts))),
    ("ddl", Lean.toJson (storeDDL whole (Core.keptTypes A.enters m.fts) A)),
    ("inputs", inputBindings m mapping A unresolved.length),
    ("keys", Lean.toJson m.keys),
    ("mandatory", Lean.toJson m.mandatory),
    ("mandatoryById", Lean.toJson m.mandatoryById),
    ("program", Lean.Json.mkObj [
      ("uniqueness", Lean.toJson program.ucs.length), ("mandatory", Lean.toJson program.mcs.length),
      ("rules", Lean.toJson program.rules.length), ("tests", Lean.toJson program.tests.length),
      ("literals", Lean.toJson program.lits.length), ("external", Lean.toJson program.xucs.length),
      ("subsets", Lean.toJson program.subs.length), ("aggregates", Lean.toJson program.aggs.length)]),
    ("obligations", Lean.toJson (m.duties.ucs.length + m.duties.mcs.length + m.duties.tests.length +
      m.duties.xucs.length + m.duties.subs.length)),
    ("modes", Lean.toJson m.modes),
    ("implications", Lean.toJson (m.implications.map fun a =>
      [a.name, if a.equality then "EQ" else "SS", a.rule.head, if a.fills m.modes then "fill" else "check"])),
    ("readings", Lean.toJson m.aliases)]
  IO.println asJson.compress
  return 0

/-- Reopen the structural relations returned by the generated declarations verb.
No package, metamodel directory, database connection or generated DDL is an input.
The emitted statements are data. Nothing is executed against the store. -/
def fromFacts (server : Bool) (writable : Bool := false) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let json ← IO.ofExcept (Lean.Json.parse input)
  let cells : List (String × List (List String)) ← IO.ofExcept (Lean.fromJson? json)
  let extensions := Core.Publication.extra.filter fun k =>
    !Core.Bootstrap.exported.contains k && cells.any (·.1 == k)
  -- Older snapshots predate the optional choice, whose absence is the structural default, the operator of a value
  -- comparison constraint, which none of them holds, and the value type that identifies an entity type.
  let expected := Core.Bootstrap.exported.filter fun k =>
    ![Core.Bootstrap.absorption, Core.Bootstrap.comparesBy, Core.Bootstrap.identifiedBy].contains k ||
      cells.any (·.1 == k)
  if !(cells.map Prod.fst).isPerm (expected ++ extensions) then
    IO.eprintln "expected one cell for each structural relation"
    return 1
  let rows := cells.flatMap fun (k, rs) => rs.map (k, ·)
  let (m, program) ← IO.ofExcept (Core.Bootstrap.replay (Core.Bootstrap.declarations rows))
  reportProgram rows m program extensions server writable

/-- Spell the formal items used by the law and binary constraint families.
Always re-lex the result, including punctuation and adjective binding. -/
def printReading (ts : List Tok) : Except String String := do
  let mut words := #[]
  for t in ts do
    match t with
    | .word w => words := words.push w
    | .kw .each => words := words.push "Each"
    | .kw .forEach => words := words.push "For each"
    | .kw .comma => words := words.push ","
    | .kw .that => words := words.push "that"
    | .kw (.quant .atMostOne) => words := words.push "at most one"
    | .kw (.quant .some) | .kw .someKw => words := words.push "some"
    | .kw (.quant .exactlyOne) => words := words.push "exactly one"
    | .kw .iff => words := words.push "iff"
    | .kw .andKw => words := words.push "and"
    | _ => throw s!"unhandled token {repr t}"
  let sentence := ((" ".intercalate words.toList).replace " ," ",").replace " - " "- "
  let raw := rawLex sentence.toList
  let back := tokens raw
  if back != ts then throw s!"lexer did not recover the sentence {sentence}"
  return sentence ++ "."

open Core.RoleVerbalization in
/-- Start at the schema's actual roles, never at the wording of
an input constraint. A failed choice leaves a key and role to inspect. -/
def roleReadings (S : Segmenter) (objs : List Verbalization.Obj) : IO Nat := do
  let schema := Core.schemaOfFast objs
  let compile := project objs
  let alts := Core.altsOf objs
  let mut failed := 0
  let mut passed := 0
  for (r,k) in (Core.namedOf objs).list.eraseDups do
    let rs := r :: alts.filterMap (fun (p,a) => if p == r then some a else none)
    for j in [0:r.mids.length + 1] do
      for s in shapes (schema.ucs, schema.mcs) k j do
        let result := do
          let some o := choose S compile rs k j s | throw "no matching form"
          let ts := Verbalization.verbalize o
          let sentence ← printReading ts
          if (Verbalization.parse S ts).map compile != some (s.projections k j) then
            throw "did not recover the compiled constraints"
          pure sentence
        match result with
        | .ok sentence =>
          IO.println s!"ROLE\t{k}\t{j}\t{sentence}"
          passed := passed + 1
        | .error why =>
          IO.println s!"UNSPOKEN\t{k}\t{j}\t{repr s.quant}\t{why}"
          failed := failed + 1
  IO.println s!"{passed} role readings recovered, {failed} unspoken"
  return failed

/-- Print the proved view laws through the same rule grammar as the app.
Reject an unhandled token. Check the printed words with the census lexer
as well as checking the reconstructed symbolic law. -/
def viewLaws : IO UInt32 := do
  for law in Core.Surface.English.laws do
    let ts := Core.Surface.English.say law
    let sentence ← IO.ofExcept (printReading ts)
    if Core.Surface.English.read ts != some law then
      throw (IO.userError s!"view law failed to round-trip: {sentence}")
    IO.println sentence
  return 0

def proofTokens (s : String) : List Tok :=
  let raw := rawLex s.toList
  tokens raw

/-- One elementary sentence per line. Punctuation in a quoted literal
is data, so only the word tokens can bind an adjective. -/
def printFact (ts : List Tok) : Except String String := do
  let mut s := ""
  for t in ts do
    let space := if s.isEmpty then "" else " "
    match t with
    | .word "-" => s := s ++ "-"
    | .word w => s := s ++ space ++ w
    | .lit v =>
      if v.contains '\n' || v.contains '\r' then throw "multiline literal in a program fact"
      s := s ++ space ++ "'" ++ v.replace "'" "''" ++ "'"
    | _ => throw s!"unexpected fact token {repr t}"
  if proofTokens s != ts then throw s!"the lexer changed a program fact {s}"
  return s ++ "."

def parseProgram (text : String) : Except String (List (List Tok)) := do
  let mut ss := #[]
  for line in text.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.isEmpty then continue
    unless t.endsWith "." do throw s!"unterminated program fact {t}"
    let ts := proofTokens (t.dropEnd 1).toString
    unless (← printFact ts) == t do throw s!"expected a quoted elementary reading at {t}"
    ss := ss.push ts
  return ss.toList

def fromProgram (server : Bool) (writable : Bool := false) : IO UInt32 := do
  let ss ← IO.ofExcept (parseProgram (← (← IO.getStdin).readToEnd))
  let extra := if writable then Core.Publication.extra else []
  let (rows,m,cs) ← IO.ofExcept (Core.ProgramReadings.reopenWith extra ss)
  if let some path ← IO.getEnv "CENSUS_POPULATION" then
    IO.FS.writeFile path (Lean.toJson rows).compress
  reportProgram rows m cs [] server writable

/-- Audit the text boundary as well as the formal tokens. The reopened
reader receives only the printed text and the fixed dictionary vocabulary. -/
def programText (b : Core.Bootstrap.Result) (design : List Core.Fact := []) : IO String := do
  let facts := b.facts ++ design
  let es := Core.ReadingMeaning.stored b.model
  let S := Core.ProgramReadings.segmenter es
  let some ss := Core.ProgramReadings.writeAll S es facts
    | do
      for f in facts do
        if (Core.ProgramReadings.say S es f).isNone then
          throw (IO.userError s!"missing or ambiguous program reading for {repr f}")
      throw (IO.userError "unspoken program")
  let text := "\n".intercalate (← IO.ofExcept (ss.mapM printFact))
  let back ← IO.ofExcept (parseProgram text)
  unless ss == back do throw (IO.userError "the text changed the program tokens")
  let extra := if design.isEmpty then [] else Core.Publication.extra
  let (rows,m,cs) ← IO.ofExcept (Core.ProgramReadings.reopenWith extra back)
  let controls := b.model.controls ++ design.filter (fun f => Core.Bootstrap.machineRelations.contains f.1)
  unless rows == facts && m.controls.isPerm controls && { m with controls := b.model.controls } == b.model && cs == b.program do
    throw (IO.userError "the program changed through English")
  return text

open Core.Surface.English Core.Surface.English.Visibility in
/-- Derivation takes just the evidence. Checking additionally compares the
first sentence (the claim) with the derived result. -/
def viewProof (path : Option String) (checkClaim : Bool) : IO UInt32 := do
  let (claim, proof) ← match path with
    | none => pure (some (say visibility), lemmas.map say)
    | some file => do
      let lines ← (sentences (← IO.FS.readFile file)).mapM fun s => do
        let ts := proofTokens s
        if (read ts).isNone then throw (IO.userError s!"Unrecognized view law: {s}")
        pure ts
      let first :: rest := lines | throw (IO.userError "Missing visibility proof")
      if checkClaim then pure (some first, rest) else pure (none, lines)
  let some conclusion := derive proof
    | throw (IO.userError "Cannot use these proof steps together. Check for duplicates or unsupported equivalences.")
  let result ← IO.ofExcept (printReading (say conclusion))
  if let some ts := claim then
    unless checkProof ts proof do
      throw (IO.userError s!"The statement and proof must both establish visibility. The proof yielded: {result}")
  IO.println result
  if path.isNone then
    IO.println "\n## Proof\n"
    for ts in proof do IO.println (← IO.ofExcept (printReading ts))
  return 0

/-- Check a reviewed metamodel against the immutable expectations of
the host. The schema side comes back from the stored relations alone. -/
def auditMeanings (S : Segmenter) (objs : List Obj) (stored : List BReading) : IO UInt32 := do
  let some es := Core.ReadingMeaning.declarations objs
    | throw (IO.userError "unresolved declaration or alternate")
  let missing := Core.DomainMeaning.missing es
  for (k, ns, phrase) in missing do IO.println s!"UNBOUND\t{k}\t{ns}\t{phrase}"
  let failures := Core.ConstraintMeaning.inspect S objs
  for o in failures do IO.println s!"UNMATCHED\t{kind o}\t{repr o}"
  if !Core.DomainMeaning.guards objs then IO.println "UNBOUND\tguard relations"
  let some b ← IO.ofExcept (Core.Bootstrap.fromReadings objs (Core.compileFast objs) stored)
    | throw (IO.userError "the metamodel did not declare its own structural relations")
  let _ ← programText b
  IO.println s!"{b.facts.length} elementary program facts recovered from English with identical executable schema"
  let reflected := Core.ReadingMeaning.subtypes objs
  let actual := Core.ReadingMeaning.stored b.model
  for e in actual do
    if !Verbalization.wfB S e.phrase then IO.println s!"UNSPOKEN\t{e.key}\t{repr e.phrase}"
  let ordinary := es.filter (·.placement.isNone)
  let extra := es.length - ordinary.length
  IO.println s!"{ordinary.length} declared relations, {extra} alternate readings, {reflected.length} reflected subtype links"
  IO.println s!"{Core.DomainKeys.entries.length} required host relations, {missing.length} unmatched signatures, {failures.length} unmatched role constraints"
  IO.println s!"{b.model.schema.ucs.length} uniqueness constraints, {b.model.mandatory.length} mandatory roles"
  if !Core.DomainMeaning.audit S objs b.model then return 1
  -- Reconstruct with a different enumeration, including the relation and
  -- role inventories, to catch mistakes at the file/implementation boundary.
  let (other, prog) ← IO.ofExcept (Core.Bootstrap.replay (Core.Bootstrap.declarations b.facts).reverse)
  unless other == b.model && prog == b.program do throw (IO.userError "row order changed the design")
  let some seed := Core.KernelSelection.read b.facts | throw (IO.userError "seed projection failed")
  unless seed == Core.KernelSeed.slice b.facts && seed.isPerm Core.seed &&
      Core.KernelLoader.load Core.givenFuel b.facts == some Core.metaSchema do
    throw (IO.userError "raw population did not reproduce the proved seed")
  unless Core.KernelClosure.closed (Core.validF prog) do
    throw (IO.userError "the installed validator uses an operation outside the pure basis")
  IO.println s!"{seed.length} seed rows recovered from {b.facts.length} structural rows, validator closed over {Core.KernelClosure.basis.length} FP operations"
  if let some path ← IO.getEnv "CENSUS_POPULATION" then
    let declared := Std.HashSet.ofList b.facts
    let entered := ((Core.factsOf objs).filter (!declared.contains ·)).eraseDups
    IO.FS.writeFile path (Lean.toJson (b.facts ++ entered)).compress
  -- Keep the expected signatures separate from the rows given to the
  -- kernel. They are used to check the result, never to dispatch facts.
  if let some path ← IO.getEnv "CENSUS_BOOT" then
    let oracle := b.model.schema.fts.map fun f => (f.name, f.roles.map Prod.snd)
    IO.FS.writeFile path (Lean.toJson (oracle,b.facts)).compress
  if let some path ← IO.getEnv "CENSUS_MEANINGS" then
    let req := Core.DomainKeys.entries.map Prod.fst
    let records := (es ++ reflected).mapIdx fun i e =>
      let (_,players,reading) := Core.DomainMeaning.signature e
      let order := (e.placement.map Prod.fst).getD (List.range players.length)
      Lean.Json.mkObj [("key", Lean.toJson e.key), ("primary", Lean.toJson e.placement.isNone),
        ("players", Lean.toJson players), ("reading", Lean.toJson reading),
        ("order", Lean.toJson (order.map (· + 1))), ("subtype", Lean.toJson (decide (i ≥ es.length))),
        ("required", Lean.toJson (req.contains e.key))]
    IO.FS.writeFile path (Lean.toJson records).compress
  IO.println s!"{actual.length} stored readings matched in both directions, including inverse roles and reversed storage order"
  return 0

/-- The fact types no rule of the sentences may deny (Core.unfixedIn), over the declared readings nm, their alternates as
and their markers dk. -/
def unfixedSaid (nm : Core.Named) (as : List (BReading × BReading)) (dk : List (String × Bool)) (objs : List Obj) :
    List String :=
  Core.unfixedIn dk (objs.filterMap (Core.ruledKeyIn nm as))
    (Core.yieldedIn (fun r => (Core.resolveIn nm as r).map (·.1)) (Core.declared objs ++ as.map (·.2)) objs)

/-- The rules and the aggregates that the sentences compile to, over what Core.keptOf keeps of them: the fact types that a
sentence declares derived (unf), those with a rule sentence that compiles to none (failed), those derived short of what
is said (short), whether all of them together are stratified, and the rules left out. -/
structure Kept where
  unf : List String
  failed : List String
  rules : List Core.Join.JRule
  aggs : List Core.Agg.ARule
  short : List String
  whole : List Core.Join.JRule × List Core.Agg.ARule
  strat : Bool
  left : List Core.Join.JRule

def Kept.of (nm : Core.Named) (as : List (Verbalization.BReading × Verbalization.BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (po : Words → List Core.Join.Leg)
    (jr : Obj → Option (Bool × Core.Join.JRule)) (cr : Obj → Option Core.Agg.ARule) (objs : List Obj)
    (S : Core.CSchema) : Kept :=
  let B := Core.mcPosOf S.mcs
  let unf := unfixedSaid nm as dk objs
  let rules := objs.flatMap (Core.ruleOfD nm as dk sp vt po jr)
  let failed := Core.failedIn nm as dk sp vt po jr cr B objs
  let aggs := Core.aggCandsIn jr sp (Core.derivedOnlyD nm as dk) cr B objs
  let whole := Core.fullOf B unf failed rules aggs
  let held := Core.byKey Core.Join.JRule.head S.rules
  { unf, failed, rules, aggs, whole
    short := Core.shortWith unf failed rules aggs (S.rules, S.aggs)
    strat := Core.stratB (Core.withAggs whole.1 whole.2)
    left := rules.filter fun r => !(held.getD r.head []).contains r && Core.posKeep B r }

/-- Of an aggregate's sentence, whether the schema sch keeps it, or why not. -/
def aggWhy (nm : Core.Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (jr : Obj → Option (Bool × Core.Join.JRule)) (sch : Core.CSchema)
    (unf short : List String) : Obj → Option String
  | .agg i c v f x ants => some <|
    if !Core.derivedOnlyD nm as dk c.r then "consequent not declared derived only" else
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
        | some a => if !Core.aggKeep (Core.mcPosOf sch.mcs) a then s!"not kept: {a.head}"
          else if sch.aggs.any (fun b => b.head == a.head && b.nkey == a.nkey && b.pos == a.pos) then "kept"
          else if !Core.deniesFull unf short a.jr then "denies a fact type derived short"
          else "left out for its strata"
  | _ => none

/-- What a fact type leads to over the steps, itself included. -/
def ledTo (steps : Std.HashMap String (List String)) (k : String) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert k
  let mut todo := [k]
  while !todo.isEmpty do
    let next := todo.flatMap fun k => steps.getD k []
    todo := []
    for k in next do
      if !seen.contains k then
        seen := seen.insert k
        todo := k :: todo
  return seen

/-- Of rules, those on a circle that passes a denial: one after another they lead from a consequent to what the rule for
it denies. No order closes them (Corollary 1, Core.Strata), so a schema that says such rules is refused. An aggregate
stands as a rule that denies each fact type it folds (Core.withAggs). -/
def circular (R : List Core.Join.JRule) : List Core.Join.JRule := Id.run do
  let mut on : Std.HashMap String (List String) := {}
  let mut back : Std.HashMap String (List String) := {}
  for r in R do
    for l in r.legs do
      on := on.insert l.ft (r.head :: on.getD l.ft [])
      back := back.insert r.head (l.ft :: back.getD r.head [])
  let mut out := #[]
  for r in R do
    let denied := (r.legs.filter (·.neg)).map (·.ft)
    if !denied.isEmpty then
      let after := ledTo on r.head
      for ft in denied.eraseDups do
        if after.contains ft then
          let before := ledTo back ft
          let round := fun k => after.contains k && before.contains k
          out := out ++ (R.filter fun q => round q.head && q.legs.any fun l => round l.ft).toArray
  return out.toList.eraseDups

/-- Refuse a schema with circular rules, by the sentences that say them. -/
def refuseCircular (nm : Core.Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (pr : Words → List Core.Join.Leg)
    (jr : Obj → Option (Bool × Core.Join.JRule)) (cr : Obj → Option Core.Agg.ARule) (B : List (String × Nat))
    (said : Array (String × Obj)) (R : List Core.Join.JRule) : IO Unit := do
  let round := circular R
  if !round.isEmpty then
    let sentences := said.toList.filterMap fun (t, o) =>
      let own := Core.withAggs (Core.ruleOfD nm as dk sp vt pr jr o)
        (Core.aggCandsIn jr sp (Core.derivedOnlyD nm as dk) cr B [o])
      if own.any round.contains then some t else none
    throw <| IO.userError <| "These rules lead in a circle to something one of them denies, so there is no order to apply them in:\n" ++
      "\n".intercalate sentences.eraseDups

/-- The nouns whose instances are fact types: Fact Type, Event Type and the subtypes of either. -/
def factTypeNouns (pairs : List (Words × Words)) : Std.HashSet String :=
  let name := fun n : Words => " ".intercalate n
  let below := pairs.foldl (fun m p => m.insert (name p.2) (name p.1 :: m.getD (name p.2) [])) {}
  Std.HashSet.ofList (["Fact Type", "Event Type"].flatMap fun n => (ledTo below n).toList)

/-- Refuse a schema with a rule that denies a fact of an object type declared open-world: that the store lacks the fact
says only that it is not known (Core.Assumption). Its fact types are open, and so is what rules derive from them. A fact
type that rules alone derive is as open as what they read. The rule that gives a count's 0 says just that none is known. -/
def refuseOpen (nm : Core.Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (pr : Words → List Core.Join.Leg)
    (jr : Obj → Option (Bool × Core.Join.JRule)) (said : Array (String × Obj)) (R : List Core.Join.JRule)
    (players : List (String × List Words)) (P : List Core.Fact) : IO Unit := do
  let types := P.filterMap fun f =>
    if f.1 == "ObjectTypeIsDeclaredOpenWorld" then f.2.head?.map (·.splitOn " ") else none
  if types.isEmpty then return
  let played := (Core.Assumption.openPlayed types players).filter (!Core.derivedOnlyIn dk ·)
  let hits := Core.Assumption.opened R played
  IO.println (s!"object types declared open-world: {types.length}, playing in {played.length} fact types, " ++
    s!"{hits.length} with what is derived from them")
  let bad := R.filter (Core.Assumption.infers hits)
  if !bad.isEmpty then
    let counts := (said.toList.filterMap fun (t, o) => (Core.Zeros.tallyOf o).map ((t, ·)))
    let sentences := said.toList.filterMap fun (t, o) =>
      if (Core.ruleOfD nm as dk sp vt pr jr o).any bad.contains && !counts.any (fun c => c.1 == t && c.2.isZero o) then some t
      else none
    unless sentences.isEmpty do throw <| IO.userError <| "These rules conclude something from the absence of a fact that may only be unknown, " ++
      "because its object type is declared open-world. Say `it is known to be false that` instead, over a fact type " ++
      "that negates it:\n" ++ "\n".intercalate sentences.eraseDups

/-- The rules that conclude something from the absence of a fact a source would have said, and what each denies. -/
def fetchedDenials (dump : Bool) (R : List Core.Join.JRule) (fetched : List String) : IO Unit := do
  let own := fetched.filter fun k => !R.any (·.head == k)
  let hits := R.filter (Core.Assumption.infers own)
  IO.println (s!"rules that conclude something from the absence of a fact only a source says: {hits.length}")
  if dump then
    for r in hits do
      IO.println s!"DENIES\t{r.head}\t{(r.legs.filter fun l => l.neg && own.contains l.ft).map (·.ft)}"

/-- Runs a report beside what follows. What it says is printed, and what stops it is thrown, where its answer is asked. -/
def beside (report : (String → IO Unit) → IO Unit) : IO (IO Unit) := do
  let said ← IO.mkRef #[]
  let t ← IO.asTask (report fun s => said.modify (·.push s))
  return do
    let done ← IO.wait t
    for s in ← said.get do IO.println s
    IO.ofExcept done

/-- What a change reaches, what is read about a subject and which derived fact types keep what is entered of them, as a
compile reports them, over the fact types stored and their map and those shown and theirs. A plan that fails its check
makes no store. -/
def planReport (A : Core.Serve.App) (whole mapping : Core.Bootstrap.Mapping) (stored fts : List (String × List Words))
    (dump : Bool) (say : String → IO Unit) : IO Unit := do
  let asked := Core.Change.asked A
  let wholes := asked.filter (·.2.isNone)
  say s!"a change is followed by lookups at {asked.length - wholes.length} roles; {wholes.length} fact types are read whole"
  for (k, _) in wholes do say s!"  {k}"
  say (s!"subjects: {A.roles.played.length} roles by the type that plays them, {A.roles.values.length} of values, " ++
    s!"{A.roles.opened.length} open; checked: {A.rolesOk}")
  let placed := whole.placed stored
  let places := Core.Sql.placesOf placed
  unless placed.all Core.Sql.Place.fits do
    throw (IO.userError "a fact type has no role or too many to be placed, so no store is made")
  let unread := Core.Publication.unasked asked places
  unless unread.isEmpty do
    for (k, j) in unread do say s!"no place has {k} at {j}"
    throw (IO.userError "a fact that a change reaches has no place to read it at, so no store is made")
  unless A.rolesOk && Core.Subject.readable A.roles places do
    throw (IO.userError "where a subject plays a role is not certain, so no store is made")
  unless A.asksRoles places do
    throw (IO.userError "a command asks a role that no place has, so no store is made")
  let widths := Core.Reach.widths A.arity
  unless Core.Serve.Commands.App.offersReady A places (widths[·]?) do
    throw (IO.userError "a menu asks a role that no place has, so no store is made")
  unless Core.Serve.Commands.viewsReady mapping fts A.cur places do
    throw (IO.userError "a page asks a role that no place has, so no store is made")
  unless A.checkable do
    throw (IO.userError "a constraint reads a role that its fact type does not have, so no store is made")
  unless A.follows do
    throw (IO.userError "what follows from a membership is not certain, so no store is made")
  if dump then for (k, j) in asked do say s!"READ\t{k}\t{j}"
  -- what the limit of a write's steps asks of an app (Core.Change.served_steps)
  let unbounded := Core.Change.unbounded A placed
  let sums := (A.whole.aggs.filter fun a => a.op == .sum || a.op == .avg).length
  say (s!"a write's steps have a limit that what it changes and reaches sets; {unbounded.length} things keep this app " ++
    s!"from it, {sums} sums and averages are taken to be the same in any order")
  for s in if dump then unbounded else unbounded.take 20 do say s!"  {s}"
  let lost := (Core.enterable A.S A.P).filter fun x => !Core.hasDefault A.enters x.1
  say (s!"entered: {A.enters.length} derived fact types keep what is entered of them; {lost.length} more take input")
  for (k, _) in lost do say s!"  {k}"

/-- Each declared reading once, by its name, with the nouns of its roles. -/
def typesIn (nm : Core.Named) (ds : List Verbalization.BReading) : List (String × List Words) := Id.run do
  let mut seen : Std.HashSet Verbalization.BReading := {}
  let mut out : Array (String × List Words) := #[]
  let mut i := 0
  for r in ds do
    if !seen.contains r then
      seen := seen.insert r
      out := out.push (Core.nameAt nm r i, Core.Join.nounsOf r)
    i := i + 1
  return out.toList

/-- Where every fact type goes, by the absorption choices and the subtype pairs of the model, or of the sentences where
there is none. -/
def placementOf (boot : Option Core.Bootstrap.Result) (objs : List Obj) (U : List (String × List Nat))
    (Mn : List (String × Nat)) (fts : List (String × List Words)) : Core.Placement :=
  let (controls, pairs) := match boot with
    | some b => (b.model.controls, b.model.parents)
    | none => (Core.Bootstrap.absorptionFacts objs, Core.absorbPairs objs)
  Core.place Core.tableColumns U Mn fts (Core.Bootstrap.keptParents controls pairs)
    (Core.Bootstrap.storageParents controls pairs)

/-- The nouns a sentence s names, each the longest declared noun, of at most longest words, its words say at that
place. -/
def nounsSaid (nounSet : Std.HashSet Words) (longest : Nat) (s : String) : List String := Id.run do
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

/-- The fact types that a function's answer states: those of the roles it yields, and those a call that succeeds asserts. -/
def answeredTypes (rowsOf : String → List (List String)) : List String :=
  (rowsOf "FunctionAssertsFactTypeOnSuccess").filterMap (·[1]?) ++
    (rowsOf "FunctionYieldsRoleFromJSONPath").filterMap fun r => r[1]?.map Core.Serve.ofRole

/-- The fact types the design states from outside an input: those a function's answer or a transition's event states, and
the events a predicate creates. A fact type marked as entered or derived is an input whoever else gives its facts, so
only an event reserves it. One with an actor's role is an input whose form holds the caller there (Crud.plan). -/
def reservedOf (modes : List (String × String)) (rowsOf : String → List (List String)) : List String :=
  let entered := Std.HashSet.ofList (modes.filterMap fun (k, mode) =>
    if mode.startsWith "semi-derived" then some k else none)
  let answered := answeredTypes rowsOf ++ (rowsOf "EventTypeCanBeCreatedByPredicate").filterMap List.head?
  (rowsOf "TransitionIsTriggeredByEventType").filterMap (·[1]?) ++ answered.filter (!entered.contains ·)

/-- What each Source reads through its Connector and what its answer yields, as the facts said of them state it, with the
number of yields of a fact type the store does not hold. -/
def fetchSpecs (rowsOf : String → List (List String)) (callModel : Core.Calls.Model) (fts : List (String × List Words)) :
    List Core.Fed.Spec × Nat := Id.run do
  let pairsOf (k : String) : List (String × String) := (rowsOf k).filterMap fun | [a, b] => some (a, b) | _ => none
  let valOf (k a : String) : Option String := ((pairsOf k).find? (·.1 == a)).map (·.2)
  let mut unresolved : Nat := 0
  let mut specs : Array Core.Fed.Spec := #[]
  for (src, fn) in pairsOf "SourceUsesConnector" do
    -- a Connector that declares no Fetcher reads by HTTP (metamodel/federation.md)
    let fetcher := (valOf "ConnectorFetchesWithFetcher" fn).getD "fetch"
    let fed := (valOf "FunctionIsBackedByFederation" fn).getD ""
    let base := (valOf "FederationHasURL" fed).getD ""
    let address := match valOf "FunctionHasCallbackURI" fn with
      | some u => if u.startsWith "http" then u
          else (if base.endsWith "/" && u.startsWith "/" then String.ofList base.toList.dropLast else base) ++ u
      | none => (valOf "SourceHasURL" src).getD base
    let ys := (rowsOf "FunctionYieldsRoleFromJSONPath").filterMap fun r => match r with
      | [f, role, path] => if f == fn then some (role, path) else none
      | _ => none
    let named := ys.filterMap fun (role, path) => do
      let (n, pos) ← Core.Calls.roleOf callModel role
      some (n, pos, path)
    unresolved := unresolved + (ys.length - named.length)
    let yields := (named.map (·.1)).eraseDups.map fun n =>
      let arity := ((fts.find? (·.1 == n)).map (·.2.length)).getD 0
      (n, (List.range arity).map fun i => ((named.find? fun x => x.1 == n && x.2.1 == i).map (·.2.2)).getD "")
    specs := specs.push {
      src, fn, fetcher, address, yields,
      registered := valOf "FunctionHasDefinitionOrigin" fetcher == some "registered",
      conn := (Core.Calls.connection rowsOf fn fed).getD "",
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
      needs := let ns := ((pairsOf "SourceIsReadWhileFactTypeHolds").filter (·.1 == src)).map fun x =>
          callModel.name x.2
        if ns.any (·.isNone) then [] else ns.filterMap id,
      alone := (rowsOf "SourceIsForAnAnswerAlone").any (·.head? == some src),
      cred := match valOf "FederationAuthenticatesWithHeader" fed with
        | some h => [h, (valOf "FederationHasCredentialEncoding" fed).getD ""]
        | none => [] }
  return (specs.toList, unresolved)

/-- The fact types filled from outside the rules: those a function's answer or a federated field states, and own, the ones
the core itself keeps. -/
def filledIn (name : String → Option String) (rows : String → List (List String)) (own : List String) : List String :=
  ((answeredTypes rows ++ (rows "FactTypeIsFederatedAtJSONPath").filterMap List.head?).eraseDups).filterMap name ++ own

/-- What the design breaks of the metamodel's deontic constraints over schemas (Core.Audit): each constraint as the
metamodel's facts P say it, with the fact types that break it. -/
def designRows (objs : List Obj) (fts : List (String × List Words)) (ucs : List (String × List Nat))
    (key : BReading → Option String) (dk : List (String × Bool)) (R : List Core.Join.JRule) (derives : List String)
    (P : List Core.Fact) : List (String × List String) :=
  let arity := Std.HashMap.ofList (fts.map fun x => (x.1, x.2.length))
  let ringed := Core.Audit.ringedBy R (Std.HashSet.ofList (objs.filterMap fun | .ring _ r => key r | _ => none))
  let given := R.foldl (fun h r => h.insert r.head) (Std.HashSet.ofList derives)
  let nested := objs.filterMap fun | .objectifies _ r => key r | _ => none
  let modes := Std.HashSet.ofList (objs.flatMap fun
    | .entityType n m =>
      let part := (((m.splitOn " ").map Core.undot).filter (!·.isEmpty))
      if part.isEmpty then [] else [(n, part), (n, n ++ part)]
    | _ => [])
  let one := Std.HashSet.ofList (ucs.filterMap fun | (k, [i]) => some (k, i) | _ => none)
  let said := fun k => (P.findSome? fun f =>
    if f.1 == "ConstraintHasText" && f.2.head? == some k then f.2[1]? else none).getD k
  let rows := [
    ("uniqueness-spans-n-minus-one", (Core.Audit.short (arity[·]?) ucs).map (·.1)),
    ("objectification-needs-spanning-uniqueness", Core.Audit.unspanned (arity[·]?) ucs nested),
    ("same-type-binary-has-ring", Core.Audit.ringless fts ringed.contains (Core.derivedOnlyIn dk)),
    ("derived-fact-type-has-rule", Core.Audit.ruleless (dk.filterMap fun d => if d.2 then some d.1 else none)
      given.contains),
    ("reference-mode-not-restated", Core.Audit.restated fts (fun k i => one.contains (k, i))
      (fun n v => modes.contains (n, v)))]
  rows.filterMap fun (k, ks) => if ks.isEmpty then none else some (said k, ks.eraseDups)

/-- Where the wordings of its program begin, with the number of what stands before them. -/
def Account.program (a : Account) : Option (Nat × String) := do
  let [from_, first, _] := (← a.field "program").splitOn " " | none
  return (← from_.toNat?, first)

/-- Whether an account is of these bytes. A compiler before this one numbered them all at once. -/
def Account.isOf (a : Account) (program : ByteArray) : Bool :=
  match a.field "program" with
  | some said => match (said.splitOn " ").map (·.toNat?) with
    | [some loose, _, _] => said == programDigest program loose
    | _ => said == toString (hash program)
  | none => false

/-- The program served, read once for all that ask for it, and whether the account beside it is of these bytes. -/
structure Program where
  bytes : ByteArray := .empty
  stands : Bool := false

def programServed (served : Option String) : IO Program := do
  let some path := served | return {}
  unless ← System.FilePath.pathExists path do return {}
  let bytes ← IO.FS.readBinFile path
  return { bytes, stands := (← accountOf (path ++ ".said")).any (·.isOf bytes) }

/-- What a sentence says, and where the parser refuses one whose clauses compare a noun with a literal, what it says with
each clause in full (Core.compared). -/
def readOne (S : Segmenter) (ts : List Tok) : Option Obj × Option Obj :=
  let asSaid := ((parseSentence S ts).map Core.Wording.plain).filter (!oneRole ·)
  (asSaid, if asSaid.isSome then none else Core.Apart.relatively (Core.compared S) ts)

/-- Whether a sentence may say a fact of instances: it quotes one, and opens as no constraint and no rule does. One told
wrongly costs time alone. -/
def mayBeFact (s : String) : Bool :=
  s.contains '\'' && !["*", "+", "Each ", "For ", "It is ", "The ", "In "].any fun w => s.startsWith w

/-! ### Changed sentences alone

A compile that reads every sentence again to find that a value or a wording changed spends all its time on what it
knows. So a compile hands the next what its sentences were read by (Short), and the next tells from the sentences that
are new, and those that are gone, whether they are of two kinds: one that says a loose fact in the words of a sentence
that did (Shape), and a fact type's with other alternate readings than it had. Any other is read with all the rest. -/

/-- The words of a sentence with each value left open, and its values. Sentences that differ in their values alone are
read alike. -/
def shapeOf (m : String) (raw : List Raw) : String × List String :=
  (raw.foldl (fun t i => t ++ match i with
    | .w s => "\x01w" ++ s
    | .p c => "\x01p" ++ c.toString
    | .ref s => "\x01r" ++ s
    | .lit _ => "\x01") m, raw.filterMap fun | .lit v => some v | _ => none)

/-- The facts that a sentence of a shape says: the fact type of each, and which of the sentence's values it is of. -/
abbrev Shape := List (String × List Nat)

def Shape.facts (p : Shape) (vals : List String) : List Core.Fact := p.map fun (k, is) => (k, is.map (vals.getD · ""))

/-- The shapes of some sentences, each with the facts it says: a shape that says the facts of all that have it. -/
def shapesOf (xs : List ((String × List String) × List Core.Fact)) : Std.HashMap String Shape :=
  let first := xs.foldl (fun h ((key, vals), fs) =>
    if h.contains key || vals.eraseDups.length != vals.length || !fs.all (·.2.all vals.contains) then h
    else h.insert key (fs.map fun f => (f.1, f.2.map vals.idxOf))) ({} : Std.HashMap String Shape)
  xs.foldl (fun h ((key, vals), fs) => match h[key]? with
    | some p => if p.facts vals == fs then h else h.erase key
    | none => h) first

/-- A fact type's sentence without its alternate readings, which stand after a stroke: its primary reading, with the
derivation mark. -/
def bare (s : String) : String :=
  match s.splitOn " / " with
  | first :: _ :: _ => first ++ ([" **", " ++", " *", semiMark].find? fun m => s.endsWith m).getD ""
  | _ => s

#guard bare "A sends B / B is sent by A ++" == "A sends B ++"
#guard bare "A sends B" == "A sends B"

/-- Whether a fact type's sentence says alternate readings. -/
def saysAlternates (s : String) : Bool := (s.splitOn " / ").length > 1

/-- How a sentence is told from others in an account, a fact type's by its primary reading. -/
def coded (declares : Bool) (s : String) : String := if declares then "/" ++ toString (hash (bare s)) else toString (hash s)

/-- What sentences are read by (Short), as far as it is known before the definitions are formed. -/
structure ReadBy where
  S : Segmenter
  words : Wordings
  /-- each fact type in its primary reading -/
  declared : List Verbalization.BReading
  /-- the alternate readings that no sentence says and an objectification implies (Core.Nested), each with the primary one -/
  implied : List (Verbalization.BReading × Verbalization.BReading)
  sub : List (Words × Words)
  shapes : Std.HashMap String Shape
  /-- the constraints that a definition is made from, and what is said of a rule for a judge by more than loose facts -/
  signed : Std.HashSet String
  held : List Core.Fact
  /-- the nouns, the sentences beside those that say loose facts, how many of them were read, and how many were not -/
  counts : Nat × Nat × Nat × Nat

/-- What the next compile reads changed sentences by, with what it makes the wordings from (Core.Worded): the model in
its primary readings, the names a grant may have, and the fact types probed for each view. -/
structure Short extends ReadBy where
  model : Core.Bootstrap.Model
  names : List String
  spots : Core.Worded.Spots

/-- The alternate readings that some fact types' sentences say, and those that are implied: the fact type, the roles in the
order of each, and the reading. -/
def alternatesOf (w : ReadBy) (primaries : Std.HashMap String String) (declaring : List String) :
    Except String (List (String × List Nat × Verbalization.BReading)) := do
  let mut pairs := #[]
  for s in declaring do
    let (m, raw) := body (semiBase s)
    unless w.words.declaration m raw == [(m, raw)] do throw s!"a declaration in other words: {s}"
    match (readOne w.S (tokens raw)).1 with
    | some (.readings r alts d) =>
      if Phrasing.doubts w.words.others raw (.readings r alts d) then throw s!"it may say something else: {s}"
      pairs := pairs ++ alts.toArray.map (r, ·)
    | _ => throw s!"not read as a fact type's: {s}"
  let mut out := #[]
  for (r, a) in pairs ++ w.implied.toArray do
    let said := " ".intercalate r.words
    let some k := primaries[said]? | throw s!"not a primary reading: {said}"
    let some (order, _) := Core.Join.permOf r a | throw s!"an alternate that does not have the roles of {said}"
    unless out.contains (k, order, a) do out := out.push (k, order, a)
  return out.toList

def gathered (alts : List (String × List Nat × Verbalization.BReading)) : Core.Worded.Alternates :=
  alts.foldr (fun (k, order, a) h => h.insert k ((order, " ".intercalate a.words) :: h.getD k [])) {}

/-- The facts that declare them. -/
def alternateFacts (alts : Core.Worded.Alternates) : List Core.Fact :=
  Core.Worded.ordered (alts.toList.flatMap fun (k, xs) => Core.Worded.facts k xs)

/-- The definition that holds the alternate readings to probe for each view. -/
def spellingsDef (probed : List ((String × String) × List Core.Serve.NavPolicy.Request)) : String × (Unit → V) :=
  (Core.Worded.spellings, fun _ => (Core.Form.const (Core.Serve.NavPolicy.targets probed)).toV)

/-- The definitions that hold the wordings, the last of a program's but for the loose facts. -/
def wordedDefs (m : Core.Bootstrap.Model) (probed : List ((String × String) × List Core.Serve.NavPolicy.Request)) :
    Core.Publication.Definitions :=
  [(Core.Worded.sayings, fun _ => (Core.Form.const (Core.Serve.sayTable m)).toV), spellingsDef probed]

/-- The wordings of a model as its compile has them, and what the next one takes them from, where that gives the same. -/
def wordedOf (m : Core.Bootstrap.Model) (schema : List Core.Fact) (names : List String)
    (rows : List ((String × String) × List Core.Serve.NavPolicy.Request)) (read : ReadBy) (declaring : List String) :
    List ((String × String) × List Core.Serve.NavPolicy.Request) × Core.Publication.Definitions × Option Short :=
  let texts := Core.Worded.texts m
  let alternate := Std.HashSet.ofList (texts.toList.flatMap (·.2))
  let (own, others) := Core.Serve.NavPolicy.apart alternate.contains rows
  let isFactType := Std.HashSet.ofList (m.speech.map (·.name))
  let model := Core.Worded.primary m
  let spots := Core.Worded.spots isFactType.contains own
  let again := do
    let alts := gathered (← alternatesOf read (Core.Worded.primaries model) declaring)
    let same ← Core.Worded.worded model alts
    return alternateFacts alts == Core.Worded.ordered (schema.filter Core.Worded.isAlternate) &&
      same.speech == m.speech && same.schema.fts == m.schema.fts && Core.Worded.probed spots texts == others
  (own, wordedDefs m others, if again.toOption == some true then some { read with model, names, spots } else none)

/-- The same beside what goes on. An app that states no schema has names alone, and one that leaves nothing to a next
compile has every spelling in one list. -/
def wordedBy (boot : Option Core.Bootstrap.Result)
    (rows : Task (List ((String × String) × List Core.Serve.NavPolicy.Request))) (names : List String)
    (read : Option (Task ReadBy)) (declaring : List String) :
    Task (List ((String × String) × List Core.Serve.NavPolicy.Request) × Core.Publication.Definitions × Option Short) :=
  Task.spawn fun _ => match boot, read with
    | some b, some r => wordedOf b.model b.facts names rows.get r.get declaring
    | some b, none => (rows.get, wordedDefs b.model [], none)
    | none, _ => (rows.get, [spellingsDef []], none)

/-- What changed sentences give: the loose facts now, with those that declare the alternate readings, what each sentence
that says one is told by, and the definitions that hold the wordings where those are others. -/
structure Changed where
  loose : List Core.Fact
  saying : List (List (List String))
  worded : Option Core.Publication.Definitions
  news : Nat

/-- Whether every clause of a sentence says one of these declared readings as it is declared. A sentence that says
something of no clause has none to say. -/
def saysOf (w : ReadBy) (known : Std.HashSet Verbalization.BReading) (b : Binding) (raw : List Raw) : Bool :=
  let (asSaid, inFull) := readOne w.S (tokens raw)
  match asSaid.orElse fun _ => inFull with
  | some (.fact r _) | some (.factType r _) => known.contains r
  | some (.entityType ..) | some (.valueType _) | some (.subtype ..) | some (.exclusiveSubtypes ..) | some (.values ..) => true
  | some o => b.says o
  | none => false

/-- A word without the number that tells one instance of an object type from another. -/
def numberless (w : String) : String :=
  if w.front.isUpper then String.ofList (w.toList.reverse.dropWhile Char.isDigit).reverse else w

/-- Whether a sentence has these words, one after the other, outside its quotes. -/
def outsideQuotes (raw : List Raw) (text : String) : Bool :=
  let said := " ".intercalate (raw.map fun | .w s => numberless s | _ => "'")
  let text := " ".intercalate ((text.splitOn " ").map numberless)
  s!" {said} ".contains s!" {text} "

/-- An object type with those above and below it, by any of whose names a clause can call an instance of it. -/
def kinOf (sub : List (Words × Words)) (n : Words) : List Words :=
  let rec go (next : Words → List Words) : Nat → List Words → List Words → List Words
    | 0, seen, _ => seen
    | fuel + 1, seen, ns =>
      match (ns.flatMap next).eraseDups.filter (!seen.contains ·) with
      | [] => seen
      | new => go next fuel (seen ++ new) new
  let below := go (fun x => (sub.filter (·.2 == x)).map (·.1)) sub.length [n] [n]
  go (fun x => (sub.filter (·.1 == x)).map (·.2)) sub.length below [n]

/-- Whether nothing but the declarations is another thing where these alternate readings came or went: none binds an
adjective, which names a column, none that came is what something else is called, and no other sentence says one, or
could be read by one. A sentence that has the words of one between its nouns is read again to know. -/
def onlyWords (w : Short) (raws : Array (String × String × List Raw)) (declaring : Std.HashSet String)
    (now : List (String × List Nat × Verbalization.BReading)) (came gone : List (String × String)) : Except String Unit := do
  let wordsOf := fun (t : String) => t.splitOn " "
  let changed := came ++ gone
  if let some x := changed.find? fun x => (wordsOf x.2).contains "-" then throw s!"it binds an adjective: {x.2}"
  let primaries := Core.Worded.primaries w.model
  let names := Std.HashSet.ofList w.names
  let all := now.map fun (k, _, a) => (k, " ".intercalate a.words)
  for (k, t) in came do
    if names.contains t || primaries.contains t || all.any (fun x => x.2 == t && x.1 != k) then
      throw s!"something else is called this: {t}"
  let readings ← changed.mapM fun (_, t) => match (readOne w.S ((wordsOf t).map .word)).1 with
    | some (.factType r _) => pure (t, r, (r.mids.map (" ".intercalate ·.1) ++ [" ".intercalate r.tail]).filter (· != ""),
        r.nouns.eraseDups.map fun n => (kinOf w.sub n).map (" ".intercalate ·))
    | _ => throw s!"not read alone: {t}"
  let other := Std.HashSet.ofList (changed.map (·.2))
  let both := w.declared ++ (now.filter fun x => !other.contains (" ".intercalate x.2.2.words)).map (·.2.2)
  let known := Std.HashSet.ofList both
  let b := Binding.of both w.sub
  for (s, _, raw) in raws do
    if declaring.contains s then continue
    for (t, _, parts, players) in readings do
      -- what stands in quotes is a value, whatever its words
      if parts.all (s.contains ·) && parts.all (outsideQuotes raw) && players.all (·.any (outsideQuotes raw)) then
        if outsideQuotes raw t || !saysOf w.toReadBy known b raw then throw s!"'{t}' may be said here: {s}"

/-- What the sentences give where those that changed are of the two kinds, or why they are read with all the rest, and
whether each that is new may still say a fact. The others stand as they stood, in their order. -/
def Short.changed (w : Short) (a : Account) (raws : Array (String × String × List Raw)) (own : String → Bool) :
    Except (Bool × String) Changed := do
  let rest := fun (why : String) => (false, why)
  let others := (← (a.rows String "others").mapError rest).toArray
  let saying ← (a.rows (List (List String)) "saying").mapError rest
  let known : Std.HashMap String (List (List String)) := saying.foldl (fun h x => match x with
    | [n] :: fs => h.insert n fs
    | _ => h) {}
  let mut i := 0
  let mut declaring : Array String := #[]
  let mut lines : Array (List (List String)) := #[]
  let mut news := 0
  let mut unread : Option String := none
  for (s, m, raw) in raws do
    let n := toString (hash s)
    if let some fs := known[n]? then lines := lines.push ([n] :: fs)
    else if others[i]? == some n then i := i + 1
    else if others[i]? == some (coded true s) then
      i := i + 1
      if saysAlternates s then declaring := declaring.push s
    else
      let (key, vals) := shapeOf m raw
      let facts := (w.shapes[key]?.map (·.facts vals)).getD []
      let free := fun (f : Core.Fact) => !(f.2.any fun v => (v.splitOn "⟦env:").length > 1) &&
        (!Core.Loose.ofRule.contains f.1 || (!w.held.contains f && f.2.getLast? != some Core.Actor.kind &&
          f.2.head?.any fun c => !c.contains '.' && !w.signed.contains c))
      if own s && !facts.isEmpty && facts.all free then
        news := news + 1
        lines := lines.push ([n] :: facts.map fun f => f.1 :: f.2)
      else if mayBeFact s then unread := unread <|> some s!"new, and in words of its own: {s}"
      else throw (rest s!"new: {s}")
  if i != others.size then throw (rest "a sentence that is not a loose fact's is gone, or stands elsewhere")
  if let some why := unread then throw (true, why)
  let alts ← (alternatesOf w.toReadBy (Core.Worded.primaries w.model) declaring.toList).mapError rest
  let now := alternateFacts (gathered alts)
  let was := ((← (a.facts "loose").mapError rest).filter Core.Worded.isAlternate)
  let facts := lines.toList.flatMap fun x => x.tail.filterMap fun | k :: vs => some (k, vs) | [] => none
  let loose := Core.Worded.ordered (facts ++ now)
  if now == Core.Worded.ordered was then return { loose, saying := lines.toList, worded := none, news }
  let texts := fun (fs : List Core.Fact) => fs.filterMap fun
    | (r, [id, t]) => if r == Core.Bootstrap.textOf then some (((id.splitOn ".alt.").headD ""), t) else none
    | _ => none
  let (before, after) := (texts was, texts now)
  (onlyWords w raws (.ofList declaring.toList) alts (after.filter (!before.contains ·)) (before.filter (!after.contains ·))).mapError rest
  let model ← (Core.Worded.worded w.model (gathered alts)).mapError rest
  unless Core.Serve.speakable model do throw (rest "a reading does not visit its roles")
  return { loose, saying := lines.toList, news
           worded := some (wordedDefs model (Core.Worded.probed w.spots (Core.Worded.texts model))) }

/-- What questions are read by, for whoever asks one later: how nouns are told, the wordings, and what is declared but the
alternate readings, which may be others by then and which the account has; and the fact types of which the store may lack
facts, with those among them that say a count. -/
structure Declared where
  S : Segmenter
  others : List Core.Wording.Reads
  objs : List Obj
  opened : List String
  least : List String
  independent : List Words
  derived : List Words

/-- The declarations among the sentences read, a fact type's in its primary reading. -/
def Declared.of (S : Segmenter) (others : List Core.Wording.Reads) (objs : Array Obj) : Declared :=
  let res := Core.resolveIn (Core.namedOf objs.toList) (Core.altsOf objs.toList)
  let key := fun r => (res r).map (·.1)
  let opened := Core.Zeros.openFacts key (Core.Unknown.openSaid objs.toList) objs.toList
  { S, others, opened := opened.toList, independent := Verbalization.independentOf objs.toList
    derived := (Core.Bootstrap.definedOf objs.toList).map (·.1)
    least := (objs.toList.filterMap fun o => (Core.Zeros.tallyOf o).bind (key ·.head.r)).filter opened.contains
    objs := objs.toList.filterMap fun
      | .readings r _ d => some (.factType r d)
      | o@(.factType ..) | o@(.entityType ..) | o@(.valueType ..) | o@(.subtype ..) | o@(.values ..) | o@(.objectifies ..)
      | o@(.exclusiveSubtypes ..) => some o
      | _ => none }

/-- The same with the alternate readings that these facts say. -/
def Declared.asking (d : Declared) (loose : List Core.Fact) : Asking :=
  let named := Core.namedOf d.objs
  let primaries : Std.HashMap String Verbalization.BReading := .ofList (d.objs.filterMap fun
    | .factType r _ => (Core.ftKeyIn named r).map (·, r)
    | _ => none)
  let alts := loose.filterMap fun
    | (k, [id, t]) =>
      if k != Core.Bootstrap.textOf || !Core.Worded.isAlternate (k, [id, t]) then none else do
        let r ← primaries[(id.splitOn ".alt.").headD ""]?
        let a ← match (readOne d.S (tokens (body t).2)).1 with | some (.factType a _) => some a | _ => none
        some (Obj.readings r [a] false)
    | _ => none
  let objs := d.objs ++ alts
  -- a fact may be said of a subtype in an alternate reading too
  { Asking.of (Phrasing.of d.S d.others objs) d.objs d.opened d.least d.independent d.derived with
    stated := .of named (Core.altsOf objs) (Core.subtypePairs d.objs) }

/-- What a compile hands the next as it holds it (app.lam.state): what it said of its store with these loose facts, the
parts of its schema for a store that was given others since, the facts its readings said but the loose ones, and the
schema's own facts. It is read by the compiler that wrote it alone, so nothing of it is
formed again; the account says the same in words for every other. The token is said in the account it belongs to. -/
structure State where
  token : String
  side : Core.Serve.Install.Side
  loose : List Core.Fact
  footing : Core.Serve.Install.Footing
  said : List Core.Fact
  schema : List Core.Fact
  /-- what changed sentences are read by alone, where it reads this compile's as the whole of it did -/
  short : Option Short := none
  /-- what a question is read by -/
  asked : Option Declared := none

private unsafe def saveStateImpl (file : System.FilePath) (s : State) : IO Unit :=
  discard <| Lean.CompactedRegion.save file `arest s #[] none (allowClosures := true)
@[implemented_by saveStateImpl] private opaque saveState (file : System.FilePath) (s : State) : IO Unit
private unsafe def readStateImpl (file : System.FilePath) : IO State := return (← Lean.CompactedRegion.read file #[]).1
@[implemented_by readStateImpl] private opaque readState (file : System.FilePath) : IO State

/-- The length of a file. -/
def sizeOf (file : System.FilePath) : IO Nat := return (← file.metadata).byteSize.toNat

/-- What the compile before handed on, where this compiler wrote it and it is of the account beside it, which says the
loose facts itself: they may have changed since. The functions in it are found again in the program that wrote it, by its
path, so one that stands elsewhere does without. -/
def stateBefore (served compiler : String) (a : Account) : IO (Option State) := do
  let file := served ++ ".state"
  if a.field "compiler" != some compiler || !(← System.FilePath.pathExists file) then return none
  let some [token, size] := (a.field "state").map (·.splitOn " ") | return none
  if size != toString (← sizeOf file) || !a.lists.any (·.1 == "loose") then return none
  try
    let s ← readState file
    return if s.token == token then some s else none
  catch _ => return none

/-- What the compile before said: the facts of its schema, with its alternate readings, which stand with the loose facts
(Core.Worded), those its readings said, and the parts of its schema, each as it was handed on or else read back from its
account. -/
structure Earlier where
  schema : Thunk (Except String (List Core.Fact))
  said : Thunk (Except String (List Core.Fact))
  footing : Thunk (Except String Core.Serve.Install.Footing)
  /-- all of it, where nothing else was said since -/
  side : Option Core.Serve.Install.Side := none

def Earlier.of (a : Account) : Option State → Earlier
  | some s =>
    let loose := (a.facts "loose").toOption.getD []
    { schema := .mk fun _ => .ok (s.schema ++ loose.filter Core.Worded.isAlternate), said := .mk fun _ => .ok (s.said ++ loose), footing := .pure (.ok s.footing)
      side := if loose == s.loose then some s.side else none }
  | none =>
    let schema : Thunk (Except String (List Core.Fact)) := .mk fun _ => do
      return (← a.facts "schema") ++ ((a.facts "loose").toOption.getD []).filter Core.Worded.isAlternate
    { schema, said := .mk fun _ => a.said
      footing := .mk fun _ => do
        let (m, S) ← Core.Bootstrap.replay (Core.Bootstrap.declarations (← schema.get))
        return .of (Core.Worded.primary m) S }

/-- What the compile before left of itself (Core.Install), where its account is of the program served, or why it is not
to be changed into this one: the .env has other values, or the account's declarations would be read another way. -/
def sideBefore (served compiler env : String) (program : IO Program) (account : Option (Account × Earlier)) :
    IO (Except String Core.Serve.Install.Side) := do
  let some (a, was) := account | return .error "the compile before left no account of what it said"
  if a.field "env" != some env then return .error "the .env changed"
  if !(← System.FilePath.pathExists (served ++ ".ddl")) || !(← program).stands then
    return .error "the account is of another program than the one served"
  if let some o := was.side then return .ok o
  let ddl := ((← IO.FS.readFile (served ++ ".ddl")).splitOn ";\n").filter (· != "")
  return do
    let o := (← was.footing.get).side (← was.said.get) ddl
    if a.field "compiler" == some compiler || a.field "reads" == some o.mark then return o
    throw "the compiler reads its declarations another way"

/-- The definition that says the loose facts to a new store (Core.Loose), the last of a program's. -/
def looseDef (loose : List Core.Fact) : Core.Publication.Definitions :=
  [(Core.Loose.name, fun _ => (Core.Form.const (Core.popObj loose)).toV)]

/-- What a compile says of the obligations that the facts before declared and those now do not (Install.unruled): a
verdict is on one of these. -/
def unruledNote (before now : List Core.Fact) : List String :=
  let duties := Std.HashSet.ofList (before.filterMap fun
    | (k, [c, "Deontic"]) => if k == Core.modality then some c else none
    | _ => none)
  let gone := (Core.Serve.Install.unruled before now).filter duties.contains
  if gone.isEmpty then [] else [s!"obligations no longer declared, with what was entered about them: {", ".intercalate gone}"]

/-- Where the list "entered" of an account begins, whose lists after it are of the schema and the facts that are not
loose: what a compile that changes neither hands on as it stands. -/
def enteredAt (account : ByteArray) : Option Nat := Id.run do
  let mark := "\"entered\":".toUTF8
  for i in [0:account.size - mark.size] do
    if account.get! i == 10 && account.extract (i + 1) (i + 1 + mark.size) == mark then return some (i + 1)
  return none

/-- What an earlier run wrote where this one writes, removed: a file can stand under a second name (sameAs), and would be
changed under both. -/
def writeAnew (path : String) : IO Unit := do
  for x in ["", ".ddl", ".places", ".kept", ".state", ".said", ".install"] do
    if ← System.FilePath.pathExists (path ++ x) then IO.FS.removeFile (path ++ x)

/-- A file that another is the same as: the same file under a second name, or a copy of it. -/
def sameAs (file of : String) : IO Unit := do
  if ← System.FilePath.pathExists of then
    try IO.FS.hardLink of file catch _ => IO.FS.writeBinFile file (← IO.FS.readBinFile of)

/-- A compile whose readings differ from those of the one before in loose facts alone (Core.Loose), or in the words of
fact types as well, whose definitions are given then (wordedDefs): the program served, but those definitions and the one
that says those facts, and the change of the store that they are. Answers what it says of the change, or nothing where
the account is not of the program served. -/
def factsAlone (path served : String) (program : IO Program) (a : Account) (loose : List Core.Fact) (fields : List (String × Lean.Json))
    (sentences : List (String × String)) (worded : Option Core.Publication.Definitions := none)
    (mark : String → IO Unit := fun _ => pure ()) : IO (Option String) := do
  let some (from_, digest) := a.program | return none
  let some after := (a.fields.getObjValAs? Nat "facts").toOption | return none
  let program ← program
  if !program.stands then return none
  let program := program.bytes
  mark "the program before"
  let account ← IO.FS.readBinFile (served ++ ".said")
  let some rest := enteredAt account | return none
  let p := Core.Loose.ofFacts (← IO.ofExcept (a.rows (String × String) "entered")) (← IO.ofExcept (a.facts "loose")) loose
  let text ← IO.mkRef ""
  let put := fun s => text.modify (· ++ s)
  if let some ds := worded then discard <| writeDefs ds 0 put
  let formed ← text.get
  let words := if worded.isSome then formed.toUTF8 else program.extract from_ after
  text.set ""
  let _ ← writeDefs (looseDef loose) 0 put
  let tail := words ++ (← text.get).toUTF8
  mark "its last definitions"
  IO.FS.withFile path .write fun h => do
    h.write (program.extract 0 from_)
    h.write tail
  mark "the program"
  for x in [".ddl", ".places", ".kept", ".state"] do sameAs (path ++ x) (served ++ x)
  writeAccount (path ++ ".said") (fields ++ [("reads", Lean.toJson (a.field "reads")),
    ("program", Lean.toJson s!"{from_} {digest} {digestTo tail tail.size}"), (Core.Loose.name, Lean.toJson from_),
    ("facts", Lean.toJson (from_ + words.size)), ("state", Lean.toJson (a.field "state"))])
    (("loose", factsText loose) :: sentences) (some (account.extract rest account.size))
  let h ← IO.FS.Handle.mk (path ++ ".install") .write
  let _ ← writeDefs (Core.Serve.Install.definitions "" (fun _ _ => "") (Core.Form.const ∘ Core.popObj) p
    (alone := true)) 0 h.putStr
  h.flush
  return some ("\n".intercalate (unruledNote (← IO.ofExcept (a.facts "loose")) loose ++ [s!"install: 0 statements change the tables; " ++
    s!"{p.adds.length} facts said, {p.drops.length} withdrawn; 0 fact types derived anew; new constraints asked: false"]))

/-- The lists by which the next compile tells the sentences that changed: those that say loose facts, each with its
facts, and the others in their order (coded). -/
def sentenceLists (raws : Array (String × String × List Raw)) (loose : Std.HashMap String (List Core.Fact))
    (declares : String → Bool) : List (String × String) :=
  let saying := raws.toList.filterMap fun (s, _) => loose[s]?.map fun fs =>
    [toString (hash s)] :: fs.map fun f => f.1 :: f.2
  let others := raws.toList.filterMap fun (s, _) => if loose.contains s then none else some (coded (declares s) s)
  [("saying", (Lean.toJson saying).compress), ("others", (Lean.toJson others).compress)]

/-- The sentences that say loose facts and nothing else, each with its facts. -/
def looseSaid (said : List (String × Option Core.Fact)) : Std.HashMap String (List Core.Fact) :=
  let all := said.foldl (fun h (s, f) => match f with
    | some f => let fs := h.getD s []; if fs.contains f then h else h.insert s (fs ++ [f])
    | none => h) ({} : Std.HashMap String (List Core.Fact))
  said.foldl (fun h (s, f) => if f.isNone && h.contains s then h.erase s else h) all

/-- The alternate readings that objectifications imply, each with the primary one: those of the links that one's sentence
is read as. -/
def impliedBy (said : Array (String × Obj)) : List (Verbalization.BReading × Verbalization.BReading) :=
  let nests := Std.HashSet.ofList (said.toList.filterMap fun | (s, .objectifies ..) => some s | _ => none)
  said.toList.flatMap fun
    | (s, .readings r alts _) => if nests.contains s then alts.map (r, ·) else []
    | _ => []

/-- What the next compile reads changed sentences by, worked out beside what goes on. -/
def readingOf (S : Segmenter) (words : Wordings) (declared : List Verbalization.BReading)
    (implied : List (Verbalization.BReading × Verbalization.BReading)) (sub : List (Words × Words))
    (signed : Std.HashSet String) (kept : List Core.Fact) (raws : Array (String × String × List Raw))
    (loose : Std.HashMap String (List Core.Fact)) (counts : Nat × Nat × Nat × Nat) : Task ReadBy := Task.spawn fun _ =>
  let lines := raws.toList.filterMap fun (s, m, raw) => loose[s]?.map (shapeOf m raw, ·)
  let (nouns, sentences, parsed, refused) := counts
  { S, words, declared, implied, sub, signed, shapes := shapesOf lines, held := kept.filter fun f => Core.Loose.ofRule.contains f.1
    counts := (nouns, sentences - lines.length, parsed - lines.length, refused) }

/-- What the readings say without the sentences of loose facts, which are told apart (Core.Loose), each with its facts,
and what the next compile reads changed sentences by. -/
structure Taken where
  loose : List Core.Fact
  saying : Std.HashMap String (List Core.Fact)
  readings : List (Obj × Option (Core.Fact × List Words))
  said : Array (String × Obj)
  objs : Array Obj
  reading : Task ReadBy

def takenApart (nm : Core.Named) (sublinks : List (Words × Words)) (inFull : Obj → Obj) (ofLibraries : List String)
    (own : String → Bool) (said : Array (String × Obj)) (objs : Array Obj)
    (readings : List (Obj × Option (Core.Fact × List Words))) (S : Segmenter) (words : Wordings)
    (raws : Array (String × String × List Raw)) (counts : Nat × Nat × Nat × Nat) (mark : String → IO Unit) : IO Taken := do
  let factOf : Obj → Option (Verbalization.BReading × List String) := fun
    | .fact r vs => some (r, vs)
    | _ => none
  let signed := Core.Loose.signed (readings.filterMap fun x => x.2.map (·.1))
  let metamodel := Std.HashSet.ofList ofLibraries
  let players := Std.HashMap.ofList (typesIn nm (Core.declared objs.toList))
  let named := factTypeNouns sublinks
  mark s!"players {players.size} {metamodel.size} {signed.size}"
  let keyed := said.toList.map fun x => (x.1, factOf (inFull x.2))
  let (mine, theirs) := keyed.partition fun x => own x.1
  let facts := fun (xs : List (String × Option (Verbalization.BReading × List String))) =>
    Std.HashSet.ofList (xs.filterMap (·.2))
  let (mine, theirs) := (facts mine, facts theirs)
  mark s!"whose {mine.size} {theirs.size}"
  let (apart, kept) := readings.partition fun (o, f) => match factOf o, f with
    | some k, some (f, ns) => mine.contains k && !theirs.contains k &&
      Core.Loose.isLoose metamodel.contains signed.contains (fun n => named.contains (" ".intercalate n))
        (players.getD f.1 []) ns f
    | _, _ => false
  let gone := Std.HashMap.ofList (apart.filterMap fun x => (factOf x.1).bind fun k => x.2.map fun f => (k, f.1))
  let isGone := fun (k : Option (Verbalization.BReading × List String)) => k.any gone.contains
  let saying := looseSaid (keyed.map fun x => (x.1, x.2.bind (gone[·]?)))
  let left := ((said.toList.zip keyed).filterMap fun (x, k) => if isGone k.2 then none else some x).toArray
  let others := objs.filter fun o => !isGone (factOf o)
  mark s!"taken out {others.size}"
  return { loose := Core.eraseDupsH (apart.filterMap fun x => x.2.map (·.1)), saying, readings := kept, said := left, objs := others
           reading := readingOf S words (Core.declared objs.toList) (impliedBy said) sublinks signed (kept.filterMap fun x => x.2.map (·.1)) raws
             saying counts }

/-- The state saved beside what goes on, with the length it has: what the account names it by, or nothing where it could
not be written, and then the next compile reads the account's lists. -/
def savedBeside (path made : String) (footing : Task (Option Core.Serve.Install.Footing))
    (nowSide : Task (Option Core.Serve.Install.Side)) (loose said schema : List Core.Fact) (short : Task (Option Short))
    (asked : Thunk Declared) :
    IO (Task (Except IO.Error (Option String))) := do
  let token := s!"{made}-{← IO.monoNanosNow}"
  IO.asTask do
    -- each is waited for in the task: what is asked in no step of its own is asked where the task is begun
    let some f ← IO.wait footing | return none
    let some now ← IO.wait nowSide | return none
    let file := path ++ ".state"
    try
      saveState file { token, side := now, loose, footing := f, said, schema, short := ← IO.wait short, asked := asked.get }
      return some s!"{token} {← sizeOf file}"
    catch _ => return none

/-- A compile from the changed sentences alone (Short.changed): done, or whether each sentence that is new may still say
a fact. -/
def changedAlone (compiler env inputs : String) (program : IO Program) (left : Option (Account × Earlier × Option Short))
    (raws : Array (String × String × List Raw)) (own : String → Bool) (files : Nat) (mark : String → IO Unit) :
    IO (Option Bool) := do
  let (some (a, _, some w), some served, some path) := (left, ← IO.getEnv "CENSUS_BEFORE", ← IO.getEnv "CENSUS_EMIT")
    | return some false
  if a.field "compiler" != some compiler || a.field "env" != some env then return some false
  match w.changed a raws own with
  | .error (facts, why) =>
    mark s!"read with all the rest: {why}"
    return some facts
  | .ok c =>
    mark s!"changed sentences: {c.news}, and {if c.worded.isSome then "other" else "the same"} words"
    -- what the other definitions are made of is as it was, but one told by it alone has other words beside it now
    let made := (a.field "made").getD ""
    let made := if c.worded.isSome then s!"{(made.splitOn " ").headD ""} {hash (c.loose.filter Core.Worded.isAlternate)}" else made
    let fields := [("compiler", Lean.toJson compiler), ("inputs", Lean.toJson inputs), ("env", Lean.toJson env),
      ("made", Lean.toJson made)]
    let lists := [("saying", (Lean.toJson c.saying).compress), ("others", (a.lists.lookup "others").getD "[]")]
    let some line ← factsAlone path served program a c.loose fields lists c.worded mark | return some false
    let (nouns, sentences, parsed, refused) := w.counts
    IO.println s!"files {files}, sentences {sentences + c.saying.length}, nouns {nouns}"
    IO.println s!"parsed {parsed + c.saying.length}, refused {refused}"
    IO.println (if c.worded.isSome then "every definition but those that hold the readings' words, and the one that says facts, is as it was"
      else "every definition but the one that says facts of the app's own is as it was")
    IO.println line
    mark "the changed sentences alone"
    return none

/-- A recipe as a caller of query writes it. -/
partial def recipeText : Core.Obj → Lean.Json
  | .a s => .str s
  | .n k => Lean.toJson k
  | .q xs => .arr (xs.map recipeText).toArray

/-- What words said to the app that is served are read by, as its compile left it, or why there is none. -/
def askingOf (served : String) : IO (Except String Asking) := do
  let some a ← accountOf (served ++ ".said") ["loose"] | return .error "the app has no compile that words are read by"
  let another := "the app was compiled by another build: compile it, and ask again"
  let some state ← stateBefore served (← digestOf (← IO.appPath)) a | return .error another
  return (state.asked.elim (.error another) fun d => .ok (d.asking ((a.facts "loose").toOption.getD [])))

/-- A question to the app that is served: the query it is, or what is said to it. -/
def replyTo (served question : String) : IO Lean.Json := do
  let none_ := fun (why : String) => Lean.Json.mkObj [("none", why)]
  let text := question.trimAscii.toString
  let raw := (body ((text.dropEndWhile (· == '?')).toString)).2
  return match ← askingOf served with
    | .error why => none_ why
    | .ok a => match a.reply raw with
      | .ask q whether known => .mkObj [("query", recipeText q.obj), ("whether", whether), ("known", known)]
      | .say vs => .mkObj [("values", Lean.toJson vs)]
      | .none why => none_ why

/-- The facts that sentences said to the app that is served say, each with what it says of who its players are, or why one
of them says none. -/
def factsIn (served : String) (said : List String) : IO Lean.Json := do
  let read := (← askingOf served).bind fun a =>
    said.mapM fun s => a.fact (body ((s.trimAscii.toString.dropEndWhile (· == '.')).toString)).2
  return match read with
    | .ok fs =>
      let row := fun (f : Core.Fact) => f.1 :: f.2
      .mkObj [("facts", Lean.toJson (fs.map (row ·.1))), ("who", Lean.toJson (fs.map (·.2.map row)))]
    | .error why => .mkObj [("none", why)]

/-- The design's rows as the store's unmet obligations are answered, each with a row for each fact type. -/
def designV (rows : List (String × List String)) : Core.Obj :=
  .q (rows.map fun (s, ks) => .q [.a s, .q (ks.map fun k => .q [.a k])])

end Census

/-- What stays empty in the calls' bodies whatever is known (Core.Calls.unfilled), so that none goes out short unnoticed. -/
private def unfilledSections (xs : List (String × String × String)) : IO Unit := do
  IO.println s!"parts of a call's body that no fact can fill: {xs.length}"
  for (fn, path, ft) in xs do
    IO.println s!"  no fact can fill: {fn} at {path}: {ft}, whose first role is not played by what the call is about"

/-- A value marked as one that stays to the end of the run. Its uses are counted no more, so that what runs side by side
over it does not wait at the count, which takes a third of a compile's time. The value is what it was. Nothing that is
running may use a part of it while it is marked, so each call says why nothing does. -/
private unsafe def keepImpl {α : Type} (a : α) : BaseIO α := Runtime.markPersistent a
@[implemented_by keepImpl] private def keep {α : Type} (a : α) : BaseIO α := pure a

open Census in
/-- What each sentence says (readOne). It depends on the sentence and the vocabulary alone, so some hundreds at a
time are read side by side. -/
private def readAll (S : Verbalization.Segmenter) (sents : Array (String × String × List Tok)) :
    BaseIO (Array ((String × String × List Tok) × Option Obj × Option Obj)) := do
  -- beside this only the compile before is read, which has no sentence of this one
  let (S, sents) ← keep (S, sents)
  let parts := (List.range (sents.size / 256 + 1)).map fun i =>
    let part := sents.extract (i * 256) ((i + 1) * 256)
    Task.spawn fun _ => part.map fun (_, _, ts) => readOne S ts
  keep (sents.zip ((parts.map Task.get).foldl (· ++ ·) #[]))

open Census in
/-- What of the facts said breaks a uniqueness, and what things lack a fact that each of them must have. -/
private def reportPopulation {β : Type} (nm : Core.Named) (sch : Core.CSchema) (boot : Option Core.Bootstrap.Result)
    (readings : List (Obj × Option (Core.Fact × β))) (loose : List Core.Fact) : IO Unit := do
  -- facts that give two values where a uniqueness allows one: the compile refuses them, so they are named here
  let saidOf := (Core.eraseDupsH (readings.filterMap (·.2.map (·.1)) ++ loose)).foldl
    (fun m f => m.insert f.1 (f.2 :: m.getD f.1 [])) ({} : Std.HashMap String (List (List String)))
  let twice := sch.ucs.eraseDups.flatMap fun (k, ps) =>
    let at_ := ((saidOf.getD k []).foldl (fun m vs => let c := ps.map (vs.getD · ""); m.insert c (vs :: m.getD c []))
      ({} : Std.HashMap (List String) (List (List String))))
    at_.toList.filterMap fun (c, rows) => if rows.length < 2 then none else some (k, c, rows)
  IO.println s!"facts said that break a uniqueness: {twice.length}"
  for (k, c, rows) in twice do
    IO.println s!"  breaks a uniqueness: {k} says of {c} each of {(rows.map fun r => r.map (·.take 100)).reverse}"
  -- things that lack a fact each of them must have: the compile refuses them too. What a rule concludes is not known here,
  -- so a mandatory role that a rule's conclusion fills is left to the compile, as is a name that stands masked for its .env.
  let ruled := (sch.lv.map (·.head)).foldl (fun (m : Std.HashSet String) h => m.insert h) {}
  -- What the compile itself says of the readings' types and roles counts as said, so that a role or a fact type which no
  -- reading declares is named here; that a thing is an instance of its type it says of everything.
  let structural := ((boot.map (·.facts)).getD []).foldl (fun (m : Std.HashMap String (List (List String))) f =>
    m.insert f.1 (f.2 :: m.getD f.1 [])) {}
  -- a fact type may be named by its reading
  let called := nm.list.foldl (fun (m : Std.HashMap String String) (r, k) =>
    (Core.Bootstrap.referredBy r.words).foldl (fun m w => m.insertIfNew w k) m) {}
  let lacks := sch.mcs.eraseDups.foldl (fun (m : Std.HashMap String (List String)) (plays, k, j) =>
    if ruled.contains k || k == Core.Bootstrap.instances then m else
    let has := (saidOf.getD k [] ++ structural.getD k []).foldl (fun (h : Std.HashSet String) vs => match vs[j]? with
      | some v => h.insert (called.getD v v)
      | none => h) {}
    let without := plays.flatMap fun (g, i) => (saidOf.getD g []).filterMap fun vs =>
      (vs[i]?.map fun v => called.getD v v).filter fun v => !has.contains v && (envRef v).isNone
    if without.isEmpty then m else m.insert k (without ++ m.getD k [])) {}
  let lacks := lacks.toList.map fun (k, xs) => (k, (Core.eraseDupsH xs).mergeSort)
  IO.println s!"things named that lack a mandatory fact: {(lacks.map (·.2.length)).sum}"
  for (k, xs) in lacks do
    let more := if xs.length > 12 then s!" and {xs.length - 12} more" else ""
    IO.println s!"  lacks a mandatory fact: {k} says nothing of {(xs.take 12).map (·.take 100)}{more}"

/-- Where two of the store's tables or columns would have one name. -/
private def reportNames (whole : Core.Bootstrap.Mapping) (stored : List (String × List Verbalization.Words)) : IO Unit := do
  let es := Core.Sql.objEnts whole.top whole.group stored
  let owns := Core.Sql.ownFts whole.group stored
  let own := whole.own
  let ons := owns.map fun x => own x.1
  for n in ons.eraseDups do
    if (ons.filter (· == n)).length > 1 then IO.println s!"APART\town table named twice\t{n}"
  let names := stored.map (·.1)
  for n in names.eraseDups do
    if (names.filter (· == n)).length > 1 then IO.println s!"APART\tfact type named twice\t{n}"
  for x in owns do
    if (es.map (·.1)).contains (own x.1) then IO.println s!"APART\town table named as an object type's\t{x.1}"
    let cs := (List.range x.2.length).map (Core.Sql.ownCol x.2)
    if cs.eraseDups.length != cs.length then IO.println s!"APART\tcolumns named twice\t{x.1}\t{cs}"
  for e in es do
    if e.1 == e.2 then IO.println s!"APART\tcolumn named as its table's key\t{e.1}"

/-- The change from what the compile before said to what this one says: the facts said then, the fact types that a read
gave then and rules give now, and what to do in the store. What stands in the way of a change hides nothing of what the
compile before read. -/
private def changeFrom (account : Option Census.Earlier) (read : Except IO.Error (Except String Core.Serve.Install.Side))
    (now : Option Core.Serve.Install.Side) := do
  let read ← read
  let some now := now | throw (IO.userError "nothing is said for a store")
  let before := match read, account with
    | .ok o, _ => some o
    | .error _, some a => a.side.or (do return (← a.footing.get).side (← a.said.get) [] : Except String _).toOption
    | _, _ => none
  return ((account.bind (·.said.get.toOption)).getD [], (before.map (Core.Serve.Install.rederived · now)).getD [],
    read.bind fun o => Core.Serve.Install.plan o now)

/-- What waits to be told: where a compile stops while some of it still runs beside it, that is waited for first, for
what it says comes before what stopped the compile. -/
initialize pending : IO.Ref (IO Unit) ← IO.mkRef (pure ())

/-- What a compile says last of all, where whoever asked for it sees the end of what it says: the sentences that hold
less than they say. -/
initialize saidLast : IO.Ref (Array String) ← IO.mkRef #[]

/-- The sentences that hold less than they say, those listed and then their number: at once, or last of all. -/
def tellShort (unheld own : Array (String × String)) (last : Bool) : IO Unit := do
  let kinds := ["is not read", "holds nothing", "derives nothing", "holds in part"].map fun k =>
    (k, (unheld.filter (·.1 == k)).size)
  let lines := (own.map fun (k, s) => s!"  {k}: {s}").push
    s!"sentences that hold less than they say: {unheld.size}, {own.size} listed: {kinds}"
  if last then saidLast.set lines else for l in lines do IO.println l

/-- An action with what it prints as a text, for it to run beside others. What it printed before it stopped is kept. -/
def apart {α : Type} (x : IO α) : IO (String × Except IO.Error α) :=
  IO.FS.withIsolatedStreams (isolateStderr := false) (m := IO) x.toBaseIO

/-- What an action that ran beside others printed is printed, and what stopped it is thrown. -/
def printOut {α : Type} (done : Except IO.Error (String × Except IO.Error α)) : IO α := do
  let (text, answer) ← IO.ofExcept done
  IO.print text
  IO.ofExcept answer

/-- What this thread prints from now on is printed after what report prints, which runs beside it. Answers the action
that waits for that, for ended and for what checked asks, which speaks first and is asked for no sooner. -/
def waitFor {α β γ : Type} (checked : Unit → Except String α) (reported : Task (Except IO.Error (String × Except IO.Error β)))
    (ended : Task (Except IO.Error (String × Except IO.Error γ))) : IO (IO Unit) := do
  let out ← IO.getStdout
  let later ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  discard <| IO.setStdout (.ofBuffer later)
  let join : IO Unit := do
    pending.set (pure ())
    discard <| IO.setStdout out
    let first ← (IO.ofExcept (checked ())).toBaseIO
    let report ← IO.wait reported
    discard <| IO.wait ended
    discard <| IO.ofExcept first
    discard <| printOut report
    IO.print (String.fromUTF8! (← later.get).data)
  pending.set join
  return join

/-- What the readings' Migrations make of the facts that were entered before (Core.Migration), and what is said of them:
of each that is carried out its source with its targets, and of each other what stands in its way. -/
def migrationsOf (A : Core.Serve.App) (nameOf : String → Option String) (rowsOf : String → List (List String)) :
    List Core.Migration.Move × List String :=
  let named := fun k => (rowsOf k).filterMap fun
    | [m, f] => some (m, (nameOf f).getD f)
    | _ => none
  let into := named "MigrationProducesFactTypeAsTarget"
  let pairs := (named "MigrationHasFactTypeAsSource").flatMap fun (m, s) => (into.filter (·.1 == m)).map fun x => (s, x.2)
  let (moves, short) := Core.Migration.plan ((A.places.map (·.1)).contains) (fun k => A.S.rules.filter (·.head == k)) pairs
  (moves, moves.map (fun m => s!"what was entered of {m.source} becomes facts of {", ".intercalate (m.becomes.map (·.1))}") ++
    short.map ("not carried out: " ++ ·))

/-- app:carry: what a compile carries from the store before, each fact as the Migrations say it now. -/
def carryOf (A : Core.Serve.App) (moves : List Core.Migration.Move) : V :=
  (if moves.isEmpty then Core.Serve.carryF A else .comp (Core.Serve.carryF A) (Core.Migration.beforeF moves)).toV

/-- The page verb of an app: its resources as the App starts with them, and its diagram. -/
def resourceOf (A : Core.Serve.App) (mapping : Core.Bootstrap.Mapping) (fts : Core.Serve.NavPolicy.Types)
    (ms : List Core.Serve.Machine) (spoken : Bool) (entities : List String) (rules : List (String × String))
    (known : Core.Obj) (design : List Core.Fact) : Core.Form :=
  let captions := Core.Publication.captions A.says.rd
  Core.Serve.Commands.diagrammed mapping fts
    (Core.Serve.Commands.ranked fts A.S.ucs (entities.eraseDups.mergeSort.map (·.splitOn " ")) captions) true
    (Core.Serve.Commands.resource mapping fts ms spoken true A.cur rules captions A.sealed known (A.S.lits ++ design))

/-- The collections whose ids the store gives, by the data types that are declared. -/
def numberedIn (m : Core.Bootstrap.Model) (mapping : Core.Bootstrap.Mapping) (A : Core.Serve.App)
    (typed : Std.HashMap String String) : List (String × String) :=
  Core.Serve.Crud.counting m mapping A (typed.toList.map fun (n, d) => ("ObjectTypeHasConceptualDataType", [n, d]))

open Census in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
def censusMain (args : List String) (service : Option IO.FS.Stream := none) : IO UInt32 := do
  if args == ["--ui-laws"] then return ← viewLaws
  if args == ["--ui-proof"] then return ← viewProof none true
  if let ["--check-ui-proof", path] := args then return ← viewProof (some path) true
  if let ["--derive-ui-law", path] := args then return ← viewProof (some path) false
  if args == ["--from-forml"] then return ← fromProgram false
  if args == ["--from-forml", "--read-server"] then return ← fromProgram true
  if args == ["--from-forml", "--write-server"] then return ← fromProgram true true
  let document := args.head? == some "--program-readings"
  let roles := args.head? == some "--role-readings"
  let meanings := args.head? == some "--meanings"
  let audit := roles || document || meanings || args.head? == some "--audit-readings"
  let args := if audit then args.tail else args
  if args == ["--from-facts"] then return ← fromFacts false
  if args == ["--from-facts", "--read-server"] then return ← fromFacts true
  if args == ["--from-facts", "--write-server"] then return ← fromFacts true true
  let t0 ← IO.monoMsNow
  let timed := (← IO.getEnv "CENSUS_TIME").isSome
  let mark (what : String) : IO Unit := do
    if timed then IO.eprintln s!"{what} at {(← IO.monoMsNow) - t0} ms"
  let mut files : Array System.FilePath := #[]
  let mut envFile : Option String := none
  -- a directory holding a package.json is a package, read as an app's check composes it (packageFiles)
  let home := (← args.findM? fun a => (System.FilePath.mk a / "package.json").pathExists).map normPath
  for a in args do
    if !(← System.FilePath.pathExists a) then
      IO.eprintln s!"no such file or directory: {a}"
      return 1
    if audit then
      files := files ++ (← mdFiles a)
    else if ← (System.FilePath.mk a / "package.json").pathExists then
      files := files ++ ((← packageFiles a (← metamodelDir)).map System.FilePath.mk).toArray
      if ← (System.FilePath.mk a / ".env").pathExists then envFile := some (normPath (a ++ "/.env"))
    else files := files ++ (← mdFiles a)
  -- what the compile before said, and what it read: where that is what this one would read, the store it serves is the
  -- one this one would build, so there is nothing to do
  let inputs ← inputsOf (files.toList.map (normPath ·.toString) ++ envFile.toList)
  if let some served ← IO.getEnv "CENSUS_BEFORE" then
    if let some a ← accountOf (served ++ ".said") then
      if a.field "inputs" == some inputs && a.field "compiler" == some (← digestOf (← IO.appPath)) &&
          a.isOf (← IO.FS.readBinFile served) then
        IO.println "install: nothing that is read changed since the compile before, so its store is served as it is"
        return 3
  if let some path ← IO.getEnv "CENSUS_EMIT" then
    if (← IO.getEnv "CENSUS_BEFORE") != some path then writeAnew path
  let mut raws : Array (String × String × List Raw) := #[]
  -- each sentence's Domain: that of the first file it is said in, the Domain its first `Domain 'X' has Description` or
  -- `has Access` sentence names
  let mut fileDom : Std.HashMap String String := {}
  let mm := (← metamodelDir) ++ "/"
  let mut appSentences : Std.HashSet String := {}
  let mut coreSentences : Std.HashSet String := {}
  -- each file's sentences are told apart beside the others', and beside them what the compile before left is read
  let servedNow ← IO.getEnv "CENSUS_BEFORE"
  let installs := (← IO.getEnv "CENSUS_EMIT").isSome && service.isNone
  let digest ← IO.asTask do digestOf (← IO.appPath)
  let left ← IO.asTask do
    let some path := servedNow | return none
    unless installs do return none
    let some a ← accountOf (path ++ ".said") ["loose", "saying", "others", "entered"] | return none
    let state ← stateBefore path (← IO.ofExcept digest.get) a
    let a ← if state.isSome then pure a else
      return (← accountOf (path ++ ".said") ["said", "schema"]).map fun a => (a, .of a none, none)
    return some (a, Earlier.of a state, state.bind (·.short))
  let cut := ((← IO.getEnv "CENSUS_SHARE").bind String.toNat?).getD formSize
  let writtenBy : IO String := do return s!"{← IO.ofExcept digest.get} {hash (← baseText)} {cut}"
  let programThen ← IO.asTask (programServed (if installs then servedNow else none))
  let programNow : IO Program := do IO.ofExcept (← IO.wait programThen)
  let texts ← files.mapM fun f => do
    let text ← IO.FS.readFile f
    return (f, Task.spawn fun _ => (sentences text).map fun s => (s, body (semiBase s)))
  for (f, text) in texts do
    let ss := text.get
    let d? := ss.findSome? (domainOf ·.1)
    let inApp := !(normPath f.toString).startsWith mm
    for (s, m, raw) in ss do
      if inApp then appSentences := appSentences.insert s
      else coreSentences := coreSentences.insert s
      raws := raws.push (s, m, raw)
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
      raws := raws.push (s, m, raw)
    envBytes := text.toUTF8
    IO.println (s!"env: {ss.length} sentences of the package's .env read with their values masked, {skipped} " ++
      "lines that are not sentences left unread")
  mark "files read"
  let (compiler, env) := (← IO.ofExcept digest.get, toString (hash envBytes))
  -- the compile before is read beside this one: its account, and what the store it serves was made from (sideBefore).
  -- Where the sentences that changed are read alone, the compile ends here (changedAlone). Where each that is new may
  -- say a fact, that waits until it is known whether loose facts alone changed (factsAlone).
  let left ← IO.ofExcept left.get
  let own := fun s => appSentences.contains s && !coreSentences.contains s
  let some alike ← changedAlone compiler env inputs programNow left raws own files.size mark | return 0
  let was := left.map fun x => (x.1, x.2.1)
  let formsThen ← IO.asTask do match servedNow with
    | some path => if installs then programBefore path (← writtenBy) (return (← programNow).bytes) else pure none
    | none => pure none
  let account := was.map (·.1)
  let readBefore : IO (Except String Core.Serve.Install.Side) := do
    let some path := servedNow | return .error "there is no compile before"
    if installs then sideBefore path compiler env programNow was else return .error "nothing is installed"
  let earlier ← if alike then pure none else some <$> IO.asTask readBefore
  mark s!"the compile before, {alike}"
  let (wordings, worded) := Wordings.read raws.toList
  let mut sents := worded
  let vocab : List Words :=
    (Core.Counts.noun :: sents.toList.flatMap fun (_, m, ts) => nouns ts ++ definedNouns m ts).filter (!·.isEmpty) |>.eraseDups
  let (read, disjoint) ← knownFalse vocab sents
  sents := read
  for s in disjoint do appSentences := appSentences.insert s
  let S := Verbalization.vocabulary vocab
  mark "words"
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
  let mut unparsed : Array String := #[]
  let mut nDefined := 0
  let mut nLiterals := 0
  for ((s, m, ts), (asSaid, inFull)) in ← readAll S sents do
    if inFull.isSome then
      nLiterals := nLiterals + 1
      if dump == some "literals" then dumped := dumped.push s
    match asSaid.orElse fun _ => inFull with
    | some o =>
      ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o)
      if s.endsWith semiMark || s.endsWith " ++" then twins := twins ++ (derivedTwin o).toArray
      if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
      if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
    | none =>
      -- a subtype's definition, said derived, declares its subtype (Verbalization.definedSubtypeOf)
      match if markedDerived m then Verbalization.definedSubtypeOf S ts else none with
      | some o => ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o); nDefined := nDefined + 1
      | none => refused := refused.push (s, m, ts)
  mark "sentences read"
  -- a definition says who the subtype's instances are too (definitionsOf)
  let defs := definitionsOf S sents.toList objs.toList
  ok := defs.rules.foldl (fun ok (s, o) => bump ok (kind o) s) ok
  said := said ++ defs.rules
  objs := objs ++ defs.objs
  refused := refused ++ defs.refused
  let units := unitModes raws.toList objs
  said := said ++ units
  objs := objs ++ units.map (·.2)
  -- a restricted constraint (`Each A that P Q`) is read where the readings the corpus declares end its restriction, a
  -- rule or facts said together whose clauses say a relative "that" with each relative clause a fact of its own
  -- (Verbalization.relative), and a mandatory on one role or a disjunctive mandatory where they name each clause's role
  -- Interpret the declaration in its vocabulary before indexing fact types.
  -- A bare declaration and its metamodel fact have one population.
  let marked := Verbalization.independentOf objs.toList
  let subtypes := (Core.subtypePairs objs.toList).map Prod.fst
  for n in subtypes do
    if n != ["Object", "Type"] && objs.contains (Verbalization.independence n) then
      throw (IO.userError s!"independence requires a primitive object type: {" ".intercalate n}")
  for o in objs do
    if let .fact r [name] := o then
      if r == ⟨["Object", "Type"], [], ["is", "independent"]⟩ && !marked.contains (name.splitOn " ") then
        throw (IO.userError s!"independence requires a declared primitive object type: {name}")
  let ordinary := Verbalization.withoutIndependence objs.toList
  objs := (ordinary ++ ((marked.map Verbalization.independentFact).filter (!ordinary.contains ·))).toArray
  -- a fact type's sentence may be a constraint in other words (reworded)
  let first := reworded S wordings said objs
  (said, objs) := without first.withdrawn said objs
  let phrased := Phrasing.of S wordings.others objs.toList
  let res0 := phrased.res
  let mut remaining := first.unread
  let mut nRestricted := 0
  let mut nRelative := 0
  mark "declarations"
  for (s, m, ts) in refused do
    match Core.restrictedIn S (Core.Denied.resolved res0) ts with
    | some o =>
      ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o); nRestricted := nRestricted + 1
      if dump == some "restricted" then
        dumped := dumped.push s!"{s}\t{(Core.atomsOf o).map fun a => " ".intercalate a.r.words}"
      if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
      if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
    | none =>
      let relative := Core.Apart.relatively (Verbalization.relative S) ts
      match relative.orElse fun _ =>
          Core.DesignReadings.qualifiedRule S (fun r => (res0 r).isSome) ts with
      | some o =>
        ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o)
        if relative.isSome then nRelative := nRelative + 1
        if relative.isSome && dump == some "relative" then
          let atoms := match o with
            | .impossible _ as => as
            | o => Core.atomsOf o
          dumped := dumped.push s!"{s}\t{atoms.map fun a => " ".intercalate a.r.words}"
        if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
        if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
      | none =>
        match (oneRoleIn S res0 ts).orElse fun _ => (disjunctiveIn S res0 ts).filter phrased.b.says with
        | some o => ok := bump ok (kind o) s; objs := objs.push o; said := said.push (s, o)
        | none => remaining := remaining.push (s, m, ts)
  mark "sentences read again"
  -- and so may one that says a fact type no sentence declares, and one nothing has read (Phrasing.again)
  let last := phrased.again said remaining
  (said, objs) := without last.withdrawn said objs
  for (_, o) in first.withdrawn ++ last.withdrawn do ok := unbump ok (kind o)
  for (s, m, ts) in last.unread do
    bad := bump bad (shape ts (m != "")) s
    unparsed := unparsed.push s
    if audit then IO.println s!"REFUSED\t{s}"
    if dump == some (shape ts (m != "")) || dump == some "all" then dumped := dumped.push s
  for (s, m, os) in first.read ++ last.read do
    if dump == some "words" then dumped := dumped.push s!"{s}\t{os.map fun o => Core.Join.sentenceText (verbalize o)}"
    -- a fact type that the sentence brings along is derived whatever the mark says of its own
    let brought := Core.declared os
    for o in os do
      ok := bump ok (kind o) s; said := said.push (s, o)
      unless objs.contains o do objs := objs.push o
      if (consequentOf o).any brought.contains then continue
      if m == "*" || m == "**" then full := full ++ (consequentOf o).toArray
      if m == "+" || m == "++" then semi := semi ++ (consequentOf o).toArray
  mark "sentences read in other words"
  -- a fact type that may be stated has rules of its own for what is stated of it (Core.Stated)
  (ok, said, objs) := withStated ok said objs
  -- a fact type marked semi-derived anywhere is declared both asserted and derived, and one marked fully derived and
  -- nowhere semi-derived has its declarations read derived where they stand; a declaration added comes after every
  -- other, so it names no fact type and moves no other's name
  let ds0 := Std.HashSet.ofList (Core.declared objs.toList)
  let as0 := Core.altsOf objs.toList
  let stored := said.toList.filterMap fun (s, o) =>
    if s.endsWith " **" || s.endsWith " ++" then
      match o with
      | .factType r _ | .readings r _ _ => some r
      | _ => none
    else if s.startsWith "** " || s.startsWith "++ " then
      (consequentOf o).bind (primaryOf ds0 as0)
    else none
  let ss := (semi.filterMap (primaryOf ds0 as0)).toList
  let sp := ss ++ twins.toList.filterMap fun
    | .factType r _ => some r
    | .readings r _ _ => some r
    | _ => none
  let fs := (full.filterMap (primaryOf ds0 as0)).toList.filter (!sp.contains ·)
  objs := objs.map (fullyDerived (.ofList fs)) ++ twins ++
    (ss.flatMap fun d => [Obj.factType d false, Obj.factType d true]).toArray
  let nSchemes := (objs.toList.filter fun o => match o with
    | .entityType _ m => !(Core.refParts m).isEmpty
    | _ => false).length
  mark "marks"
  if dump == some "compound" then dumped := dumped ++ compoundLines objs.toList
  refuseUnsettled objs.toList
  let whole := SaidWhole.of said objs
  said := whole.said
  objs := whole.objs
  let nImplied := whole.implied
  -- a clause that says a declared reading's bound adjectives bare reads that reading (Binding.clauses)
  let binding := Binding.of (Core.declared objs.toList ++ (Core.altsOf objs.toList).map (·.2))
    (Core.subtypePairs objs.toList) (Core.valueNouns objs.toList)
  mark "compounds"
  -- what another app of these readings holds stands in its pages under the fact type's own name (Core.Peer)
  unless (Core.Peer.types objs.toList).isEmpty do
    let nm := Core.namedOf objs.toList
    let fields := (Core.Peer.fields objs.toList (Core.ftKeyIn nm)
      ((objs.filterMap consequentOf).filterMap (primaryOf ds0 as0)).toList).toArray
    said := said ++ fields.map fun o => (((Core.Join.sentenceText (Verbalization.verbalize o)).dropEnd 1).toString, o)
    objs := objs ++ fields.filter (!objs.contains ·)
  let nBare := (objs.toList.filter fun o => binding.clauses o != o).length
  objs := objs.map binding.read
  let tested := Restated.of binding said objs
  said := tested.said
  objs := tested.objs
  let dsB := tested.ds
  mark "clauses"
  -- a clause said of a subtype, of what identifies an instance or of a sibling type is read in full (Core.InFull.raise)
  let full0 := FullReading.of dsB objs.toList
  let inFull := full0.read
  let raised := full0.changes objs.toList
  let nFull := raised.length
  if dump == some "infull" then dumped := dumped ++ raised
  objs := objs.map inFull
  mark "clauses in full"
  -- a sentence that compares two values and gives neither a constraint nor a rule is refused, with the reason, and
  -- compiled no further (Core.comparisonFaults), and so is one that refers to one of two instances (Core.Apart.faults)
  let faults := Core.comparisonFaults objs.toList ++ Core.Apart.faults objs.toList
  let mut idle : Array String := #[]
  unless faults.isEmpty do
    let mut kept := #[]
    for (s, o) in said do
      match faults.lookup (inFull o) with
      | none => kept := kept.push (s, o)
      | some why =>
        ok := unbump ok (kind o)
        bad := bump bad why s
        idle := idle.push s
        if audit then IO.println s!"REFUSED\t{s}\t{why}"
        if dump == some "all" then dumped := dumped.push s
    said := kept
    objs := objs.filter fun o => (faults.lookup o).isNone
  unless Core.enumerationsOK objs.toList do
    let vals := Core.valsOf objs.toList
    let clash := ((vals.filter fun p => !Core.enumerationsOK (vals.filterMap fun q =>
      if q.1 == p.1 then some (.values q.1 q.2) else none)).map (" ".intercalate ·.1)).eraseDups
    throw (IO.userError s!"empty, malformed or conflicting value declarations of {", ".intercalate clash}")
  -- Inspect the exact normalized objects before the bootstrap. Keep all
  -- rejections, including failed fact resolution after a successful parse.
  if audit then
    if files.isEmpty then throw (IO.userError "expected Markdown readings to inspect")
    let refusedCount := bad.fold (fun n _ v => n + v.1) 0
    let readFact := Core.instanceOfIn (Core.Reader.of (Core.namedOf objs.toList) (Core.altsOf objs.toList)
      (Core.subtypePairs objs.toList))
    let mut outside := 0
    let mut unread := 0
    for o in objs do
      let ts := Verbalization.verbalize o
      if !Verbalization.wf S o || Verbalization.parse S ts != some o then
        outside := outside + 1
        IO.println s!"OUTSIDE\t{kind o}\t{repr o}"
      if let .fact r vs := o then
        if (readFact o).isNone then
          unread := unread + 1
          IO.println s!"UNRESOLVED\t{" ".intercalate r.words}\t{repr vs}"
    if document then
      unless refusedCount + outside + unread == 0 do throw (IO.userError "unresolved source readings")
      let some b ← IO.ofExcept (Core.Bootstrap.fromReadings objs.toList (Core.compileFast objs.toList) stored)
        | throw (IO.userError "expected a self-describing metamodel")
      IO.println (← programText b)
      return 0
    IO.println s!"{sents.size} sentences, {objs.size} normalized objects, {refusedCount} refused, {outside} outside the round trip, {unread} unresolved facts"
    let unspoken ← if roles then roleReadings S objs.toList else pure 0
    if meanings && refusedCount + outside + unread == 0 then
      return ← auditMeanings S objs.toList stored
    return if refusedCount + outside + unread + unspoken == 0 then 0 else 1
  if timed then IO.eprintln s!"parse {(← IO.monoMsNow) - t0} ms"
  let nm := Core.namedOf objs.toList
  let as := Core.altsOf objs.toList
  let declaredBy := fun (said : Array (String × Obj)) (sources : Std.HashSet String) =>
    said.toList.filterMap fun (s,o) => do
      guard (sources.contains s)
      match o with
      | .factType r _ | .readings r _ _ => Core.ftKeyIn nm r
      | _ => none
  -- CSDP step 1. Use one resolution for the report and the population.
  -- It includes objectifications, alternates and the whole subtype relation.
  let sublinks := Core.subtypePairs objs.toList
  let asked := (Core.Reader.of nm as sublinks).asked objs.toList
  let readFact := asked.instanceOf
  let factOf : Obj → Option (Verbalization.BReading × List String) := fun
    | .fact r vs => some (r, vs)
    | _ => none
  let mut readings := (objs.toList.filter fun o => (factOf o).isSome).map fun o => (o, readFact o)
  mark s!"facts read {readings.length}"
  -- a thing that another system holds may have facts the store lacks, so what must be there is not checked of it
  let opened := Std.HashSet.ofList (Core.Unknown.openTypes (readings.filterMap fun x => x.2.map (·.1)))
  let weaker := (said.toList.map Prod.snd).filter fun o => Core.Unknown.left opened.contains o != some o
  said := said.filterMap fun (s, o) => (Core.Unknown.left opened.contains o).map (s, ·)
  objs := objs.filterMap (Core.Unknown.left opened.contains)
  -- the facts that no definition is made from are taken out of what follows (Core.Loose), but for the store's first
  -- write and the change to it
  let taken ← if installs then
      some <$> takenApart nm sublinks inFull (declaredBy said coreSentences) own said objs readings S wordings raws
        (vocab.length, sents.size, ok.fold (fun n _ v => n + v.1) 0, bad.fold (fun n _ v => n + v.1) 0) mark
    else pure none
  let mut loose := (taken.map (·.loose)).getD []
  if let some t := taken then
    readings := t.readings
    said := t.said
    objs := t.objs
  -- what every other definition is made from, and what stays of the readings beside the sentences that say loose facts
  let made := toString (hash (← baseText, objs.toList, said.toList.map fun (s, o) =>
    (s, o, fileDom[s]?, appSentences.contains s, coreSentences.contains s), unparsed.toList, home, envFile))
  let fields := [("compiler", Lean.toJson compiler), ("inputs", Lean.toJson inputs), ("env", Lean.toJson env),
    ("made", Lean.toJson made)]
  -- the sentences that say loose facts, and the others, for the next compile to tell what is new (Short.changed)
  let declaring := Std.HashSet.ofList (said.toList.filterMap fun
    | (s, .readings ..) | (s, .factType ..) => some s
    | _ => none)
  let sentences := fun (_ : Unit) => sentenceLists raws ((taken.map (·.saying)).getD {}) declaring.contains
  if timed then IO.eprintln s!"the loose facts: {loose.length} at {(← IO.monoMsNow) - t0} ms"
  if let (some served, some a, some path) := (servedNow, account, ← IO.getEnv "CENSUS_EMIT") then
    if installs && a.field "compiler" == some compiler && a.field "env" == some env && a.field "made" == some made then
      let words := ((a.facts "loose").toOption.getD []).filter Core.Worded.isAlternate
      if let some line ← factsAlone path served programNow a (Core.Worded.ordered (loose ++ words)) fields (sentences ()) then
        IO.println s!"files {files.size}, sentences {sents.size}, nouns {vocab.length}"
        IO.println s!"parsed {ok.fold (fun n _ v => n + v.1) 0}, refused {bad.fold (fun n _ v => n + v.1) 0}"
        IO.println "every definition but the one that says facts of the app's own is as it was"
        IO.println line
        if timed then IO.eprintln s!"the facts alone at {(← IO.monoMsNow) - t0} ms"
        return 0
  let (parsed, sh) := Core.compileFast objs.toList
  mark s!"compiled {parsed.rules.length} rules"
  -- the constraints that warn, stored and read back beside those that refuse
  let sp := Core.Join.subPairs objs.toList
  let res := Core.resolveIn nm as
  let vals' := (Core.valueNouns objs.toList).contains
  let jr := Core.Join.jruleOfIn sp vals' res
  let pl := Core.playedIn (Core.roleTable nm objs.toList)
  let pa := Core.playedAllIn (Core.roleTableAll sp nm objs.toList)
  let dsch := Core.Bootstrap.withDuties objs.toList sh (Core.deonticOfIn nm as sh pl pa jr objs.toList)
  -- what the compile before said, whose declarations keep their ordinals (Core.Bootstrap.placed)
  let placed := if installs then some ((was.bind (·.2.schema.get.toOption)).getD []) else none
  -- one name per thing (Core.Contribution.declaredTwoWays): said before the readings are taken as a schema, which has
  -- no place for a second way
  let twoWays : List (String × List (String × String)) := Core.Contribution.declaredTwoWays said.toList
  IO.println s!"names declared in two ways: {twoWays.length}"
  for (n, ways) in twoWays do
    let told : List String := ways.map fun (w : String × String) =>
      "`" ++ w.2 ++ "`" ++ (match fileDom[w.2]? with | some d => s!" (Domain '{d}')" | none => "")
    IO.println s!"  is declared in two ways: {n}: {" and ".intercalate told}"
  -- a census names them; a compile would store facts of two things under one name, so it stops
  if installs && !twoWays.isEmpty then
    let names := ", ".intercalate (twoWays.map (·.1))
    throw (IO.userError (s!"One name stands for two things, so nothing is compiled: {names}. The list above says where " ++
      "each is declared. Give one of the two another name, or declare both in the same way."))
  -- what the reports and the violations say of the sentences, worked out beside the schema: the program that the schema
  -- gives is the one that the sentences give (fromReadings), so its rules and its counts are theirs
  let dk := Core.declsIn nm objs.toList
  let pr := Core.playedArIn (Core.roleTableAr sp nm objs.toList)
  let po := Core.popIn sp res vals' pr
  let cs := Core.calcSaidD nm parsed.ucs objs.toList
  let cr := Core.calcOfD nm as dk sp jr cs
  let rulesKept := let objs := objs.toList; Task.spawn fun _ => Kept.of nm as dk sp vals' po jr cr objs parsed
  let claimed := said.toList.filterMap fun (s, o) =>
    let o := inFull o
    if Core.Contribution.claims o then some (s, o) else none
  let given := let objs := objs.toList; Task.spawn fun _ => Core.Contribution.givenFast objs sh (claimed.map Prod.snd)
  let mustPlay := let objs := objs.toList; Task.spawn fun _ => Core.Bootstrap.participationOf objs parsed
  let oughtPlay := let objs := objs.toList; Task.spawn fun _ => Core.Bootstrap.participationOf objs dsch
  let falling := let objs := objs.toList
    Task.spawn fun _ => heldShort objs sh parsed dsch oughtPlay.get
      (fun c => (Core.callIn sp res vals' cs.fns c).isSome) (claimed.zip given.get)
  let oneOb := fun (o : Verbalization.Obj) => Core.deonticOfIn nm as sh pl pa jr [.deontic .obligatory o]
  -- what each obligation gives of the constraints that warn, with its tests over typed instances
  let owed := said.toList.flatMap fun (s, o) => (Core.obliged o).map (s, ·)
  let owes := let objs := objs.toList; Task.spawn fun _ => (owed.map Prod.fst).zip
    (Core.Bootstrap.withFiled objs (dsch, sh) oughtPlay.get (owed.map fun (_, x) => (x, oneOb x)))
  -- what each sentence gives of the constraints that refuse a write, and of those that warn, for a violation to be
  -- answered with the sentence
  let told := fun (s : String) => String.ofList (s.toList.dropWhile fun c => c == '*' || c == '+' || c == ' ') ++ "."
  let refuses := let objs := objs.toList; Task.spawn fun _ =>
    (Core.Bootstrap.withFiled objs (parsed, sh) mustPlay.get ((claimed.map Prod.snd).zip given.get)).zip
      (claimed.map fun (s, _) => told s) ++ (Core.Bootstrap.withImplied objs mustPlay.get).map fun (c, o) =>
        (c, Core.Join.sentenceText (Verbalization.verbalize o))
  -- a compile goes on with the schema while its facts are read back, and with what it tells of the readings: it waits
  -- for both before it keeps or writes anything (join)
  let early := installs && (← IO.getEnv "CENSUS_LEAN").isNone && (← IO.getEnv "CENSUS_SCHEMA").isNone && dump.isNone
  let handed ← IO.ofExcept (if early then Core.Bootstrap.handed objs.toList (parsed, sh) stored placed dsch
    else (Core.Bootstrap.fromReadings objs.toList (parsed, sh) stored placed dsch).map fun b => b.map Core.Bootstrap.Handed.of)
  let boot := handed.map (·.result)
  mark s!"the readings as a schema {(boot.map (·.facts.length)).getD 0}"
  if let some b := boot then
    IO.println (s!"bootstrap: {b.model.schema.fts.length} fact types, {b.model.schema.ucs.length} keys, " ++
      s!"{b.model.mandatory.length} mandatory roles, {b.model.implications.length} comparisons, " ++
      s!"{b.facts.length} structural facts")
  let sch := if let some b := boot then b.program else Core.Bootstrap.withParticipation objs.toList (parsed, sh)
  if timed then IO.eprintln s!"the schema read: {sch.rules.length} rules at {(← IO.monoMsNow) - t0} ms"
  let ds := Core.declared objs.toList
  let ik := Core.ftKeyIn nm Core.instReading
  let fts := if let some b := boot then b.model.fts else typesIn nm ds
  let U := sch.ucs
  let Mn := sch.mcs.map (·.2)
  let placed := placementOf boot objs.toList U Mn fts
  let top := placed.top
  let quick := placed.quick U Mn
  let g := quick.ask
  let independent := if let some b := boot then b.model.independentTypes else marked.mergeSort
  let refs := Core.independentIn top g fts independent
  let ftm : Std.HashMap String (List Words) := fts.foldl (fun m x => m.insert x.1 x.2) {}
  let drs := objs.toList.filter fun o => match o with | .drule .. => true | _ => false
  let joined := Task.spawn fun _ => drs.filterMap jr
  -- what is told of the readings and what they give
  let report : IO (Option UInt32) := do
    let nOk := ok.fold (fun n _ v => n + v.1) 0
    let nBad := bad.fold (fun n _ v => n + v.1) 0
    IO.println s!"files {files.size}, sentences {sents.size}, nouns {vocab.length}"
    IO.println s!"parsed {nOk}, refused {nBad}"
    IO.println s!"sentences a clause of which says a declared reading's bound adjective bare: {nBare}"
    IO.println s!"restricted constraints read where the declared readings end their restriction: {nRestricted}"
    IO.println s!"rules and facts said together read with each relative clause a fact of its own: {nRelative}"
    IO.println s!"rules and facts said together read with each comparison with a literal in full: {nLiterals}"
    IO.println s!"subtype definitions read as the subtype they declare: {nDefined}"
    IO.println s!"sentences with a clause read in full: {nFull}"
    IO.println (s!"sentences requiring a fact of a thing that another system holds, so that its lack is only unknown: " ++
      s!"{weaker.length}, of {opened.size} object types")
    IO.println (s!"compound reference schemes: {nSchemes}, abbreviating {nImplied} sentences the corpus " ++
      "does not say")
    let unread := readings.filterMap fun (o, f) => if f.isNone then some o else none
    let arityOff := unread.filter fun o => match o with
      | .fact r vs => vs.length != (Core.Join.nounsOf r).length
      | _ => false
    IO.println (s!"facts said: {readings.length + loose.length}; read into their declared fact types: " ++
      s!"{readings.length + loose.length - unread.length}; unread: {unread.length} ({arityOff.length} with a number of values their " ++
      s!"reading does not have, {unread.length - arityOff.length} with no unambiguous reading)")
    reportPopulation nm sch boot readings loose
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
    let ar := (Core.eraseDupsH (Core.declared objs.toList)).map fun r => r.mids.length + 1
    IO.println s!"declared fact types by arity: {(List.range 6).map fun k => (k, (ar.filter (· == k)).length)}, more {(ar.filter (· > 5)).length}"
    if timed then IO.eprintln s!"schema {(← IO.monoMsNow) - t0} ms"
    let js := joined.get
    let nJ := objs.toList.filter fun o => match o with | .jrule .. => true | _ => false
    IO.println s!"join subset sentences: {nJ.length}, compiled to {sch.subs.length} pairs of joins"
    let jok := js.filter fun p => Core.Join.positiveB p.2 && Core.Join.safeB p.2
    let neg := js.filter fun p => !Core.Join.positiveB p.2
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
    let vt := Core.valTestsOfV pr vals
    let rings := objs.toList.filter fun o => match o with | .ring .. => true | _ => false
    let rt := (rings.flatMap (Core.ringOfD nm as)).eraseDups
    let choices := objs.toList.filter fun o => match o with | .choice .. => true | _ => false
    let ct := choices.flatMap (Core.choiceOfIn sp vals' res sh pl)
    let disjs := objs.toList.filter fun o => match o with | .disj .. => true | _ => false
    let dt := disjs.flatMap (Core.choiceOfIn sp vals' res sh pl)
    let deonDisjs := objs.toList.filter fun o => match o with | .deontic _ (.disj ..) => true | _ => false
    let it := objs.toList.flatMap (Core.conjTestsIn jr false)
    let cts := (objs.toList.flatMap (Core.comparisonsIn sp res vals' [])).eraseDups
    let roleChoices := objs.toList.filter fun o => match o with | .choiceOf .. => true | _ => false
    let rct := roleChoices.flatMap (Core.choiceOfIn sp vals' res sh pl)
    let one : Verbalization.Obj → Bool := fun o => match o with
      | .disj _ _ [_] | .deontic _ (.disj _ _ [_]) => true
      | _ => false
    IO.println (s!"the core's membership tests: {fw.length} of rules whose consequent is declared asserted only, " ++
      s!"{parsed.tests.length - fw.length - vt.length - rt.length - ct.length - dt.length - rct.length - it.length -
        cts.length} " ++
      s!"of an equality's converse, {vt.length} of a value constraint, {rt.length} of a ring constraint, " ++
      s!"{ct.length} of a choice, {dt.length} of a disjunctive mandatory or a mandatory on one role, " ++
      s!"{rct.length} of the {roleChoices.length} choices over roles, {it.length} of facts said together as " ++
      s!"impossible, {cts.length} of a value comparison, {sch.tests.length - parsed.tests.length} over typed instances, a ring test two sentences give counted once")
    for (o, why) in Core.mixedComparisons objs.toList do
      if let some (s, _) := said.find? fun p => inFull p.2 == o then
        IO.println s!"a value comparison of two data types, {why}: {s}"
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
    let obliged := objs.toList.flatMap Core.obliged
    let gives := obliged.filter fun o => let d := oneOb o
      !(d.ucs.isEmpty && d.mcs.isEmpty && d.tests.isEmpty && d.xucs.isEmpty)
    let prohibited := objs.toList.filter fun o => match o with | .impossible true _ => true | _ => false
    let pt := objs.toList.flatMap (Core.conjTestsIn jr true)
    IO.println (s!"the deontic schema, of {obliged.length} obliged sentences, {gives.length} giving a constraint: " ++
      s!"{dsch.ucs.length} uniqueness, {dsch.xucs.length} external uniqueness, {dsch.mcs.length} mandatory, " ++
      s!"{dsch.tests.length} membership tests, {pt.length} of them of the {prohibited.length} prohibitions")
    mark "the deontic schema"
    -- a sentence that says a constraint or a rule and gives the schema nothing is named, as is one the parser refuses:
    -- each of the package's own, and where CENSUS_DUMP=nothing asks the metamodel's too (Core.Contribution)
    let mut unheld : Array (String × String) := unparsed.map ("is not read", ·) ++ unplaced said unread ++
      idle.map ("holds nothing", ·)
    let given := given.get
    unheld := unheld ++ falling.get
    let own := unheld.filter fun (_, s) => dump == some "nothing" || (appSentences.contains s && !coreSentences.contains s)
    tellShort unheld own installs
    mark "what each sentence gives"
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
      | .choice _ x cs => (Core.clausesIn sp vals' res x cs).isSome
      | _ => false
    let byHolds := fun (os : List Verbalization.Obj) =>
      let ks := os.map fun o => match o with
        | .choice .atMostOne .. => "at most one" | .choice .exactlyOne .. => "exactly one"
        | .choice .atLeastOne .. => "at least one" | _ => ""
      ks.eraseDups.map fun k => (k, (ks.filter (· == k)).length)
    IO.println (s!"choices whose every clause names a unary fact type or a subtype of their noun: " ++
      s!"{byHolds (choices.filter clausesNamed)} of {choices.length}; the rest, a clause no declared " ++
      s!"unary reading or subtype: {byHolds (choices.filter (!clausesNamed ·))}")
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
        if unnamed (inFull o) then IO.println s!"QUANT\t{s}"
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
    if let some path ← IO.getEnv "CENSUS_LEAN" then
      if boot.isNone then
        IO.eprintln "Name a package, a folder that has a package.json: the types of its values are the metamodel's to say."
        return some 1
      let mine := fun (s : String) => appSentences.contains s && !coreSentences.contains s
      let module := Core.ToLean.upperName (((path.replace "\\" "/").splitOn "/").getLast?.getD path |>.replace ".lean" "")
      let source := Core.ToLean.Source.of module s!"The readings of {", ".intercalate (args.map fun a => ((normPath a).splitOn "/").getLast?.getD a)}."
        ((said.toList.filter fun x => mine x.1).map Prod.snd) objs.toList (Core.ftKeyIn nm) (Core.derivedOnlyIn dk)
        (readings.filterMap (fun x => x.2.map Prod.fst) ++ loose)
        ((claimed.zip given).filterMap fun ((s, _), c) => if mine s then some (s, c) else none) sch Core.Bootstrap.instances
      let made := Core.ToLean.write { source with short := (unheld.toList.filter fun x => mine x.2).map fun (k, s) => (s, k) }
      IO.FS.writeFile path made.text
      IO.println (s!"written as Lean: {made.types} fact types, {made.rules} rules and {made.facts} facts; " ++
        s!"{made.left.length} sentences left out")
      return some 0
    if let some path ← IO.getEnv "CENSUS_SCHEMA" then
      return some (← schemaReport path args files said.toList objs.toList (readings.filterMap fun x => x.2.map Prod.fst) nm
        { top, group := g, keys := U, mandatory := Mn, fts, extra := refs, own := id } unheld.toList (claimed.zip given))
    rmapReport dump mark objs.toList { top, group := g, keys := U, mandatory := Mn, fts, extra := refs, own := id }
      placed.funcs placed.parents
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
    -- the rules and the aggregates as Core.keptOf keeps them
    let { unf, failed, rules := pre, aggs := cands, short, whole, strat, left } := rulesKept.get
    let B := Core.mcPosOf sch.mcs
    let shortDenial : Core.Join.Leg → Bool := fun l => l.neg && unf.contains l.ft && short.contains l.ft
    let keptD := (sch.rules.filter fun r => r.legs.any fun l => l.neg && unf.contains l.ft).length
    IO.println (s!"join rules denying a fact type a sentence declares derived: {keptD} kept, {left.length} left " ++
      s!"out for denying one the rules derive short of what the sentences say")
    mark "join rules denying"
    if !strat then refuseCircular nm as dk sp vals' po jr cr B said (Core.withAggs whole.1 whole.2)
    IO.println s!"strata the rules are closed in: {(Core.strata sch.rules).length}"
    mark "strata"
    IO.println (aggregateReport (objs.toList.countP fun o => match o with | .agg .. => true | _ => false) sch)
    mark "aggregates"
    if dump == some "aggs" then
      for (t, o) in said do
        if let some why := aggWhy nm as dk sp jr sch unf short o then IO.println s!"AGG\t{why}\t{t}"
    IO.println (s!"join rules left out for deriving no value at a position a mandatory constraint reads: " ++
      s!"{(pre.filter fun r => !Core.posKeep B r).length}")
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
      -- what is short of itself, not for reading what is: a fact type with a sentence that compiles to no rule, or none
      for k in short do
        if failed.contains k then IO.println s!"SHORT\t{k}\ta sentence that says a rule for it gives none"
        else if !pre.any (·.head == k) && !cands.any (·.head == k) then
          IO.println s!"SHORT\t{k}\tno sentence says a rule for it"
    return none
  let ending : IO Unit := do
    let js := joined.get
    let jok := js.filter fun p => Core.Join.positiveB p.2 && Core.Join.safeB p.2
    let neg := js.filter fun p => !Core.Join.positiveB p.2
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
          if (Core.Join.jsubOfIn sp vals' res o).isEmpty then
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
  let reported ← if early then IO.asTask (apart report) else (fun code => .pure (.ok ("", .ok code))) <$> report
  let ended ← if early then IO.asTask (apart ending) else pure (.pure (.ok ("", .ok ())))
  unless early do if let .ok (_, .ok (some code)) := reported.get then return code
  let join ← if early then waitFor (fun _ => handed.mapM Core.Bootstrap.Handed.settled) reported ended else pure (pure ())
  if let some path ← (if service.isSome then pure (some "") else IO.getEnv "CENSUS_EMIT") then
    -- The fold supplies advances. Keep the seed and projection rules in the shared model.
    let cur := (Core.ftKeyIn nm ⟨Core.Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩).getD ""
    let passed := (Core.ftKeyIn nm ⟨Core.Join.instanceNoun, [(["has", "passed"], [], ["Transition"])], []⟩).getD ""
    let stamp (what : String) (n : Nat) : IO Unit := do
      if timed then IO.eprintln s!"{what}: {n} at {(← IO.monoMsNow) - t0} ms"
    stamp "the report" 0
    -- the places the store keeps, each holding the positions the mandatory constraints read
    let places := Core.placesIn nm dk
    -- Use the positions recovered from the declarations in both emitters.
    -- The authored inventory independently checks admission at publication.
    let P := if let some b := boot then Core.Serve.inputPlaces b.model sch else Core.fitPlaces sch places
    unless P.isPerm (Core.fitPlaces sch places) do
      throw (IO.userError "reconstructed input positions differ from the asserted declarations")
    IO.println s!"places: {places.length}, of which {places.length - P.length} lack a position a mandatory reads"
    stamp "places" P.length
    if service.isNone then IO.FS.writeFile (path ++ ".places") ("".intercalate (P.map fun p => s!"{p.1}\t{p.2}\n"))
    -- the store's statements (Core.Sql): the create statement of each of the map's tables, one a line, and each fact
    -- type's read, put and drop statements in a table keyed by its name, which the store's forms look it up in
    let pascal := if let some b := boot then b.model.pascal else pascalNames nm ds
    -- what is entered of a derived fact type is stored under a name of its own, which no caller sees (Core.Entering)
    let enters := Core.entersOf sch P [ik.getD "", cur, passed]
    let stored := Core.keptTypes enters fts
    let keys := Core.keptKeys sch enters
    let mapOver := fun shown =>
      let placing := placementOf none objs.toList keys Mn stored
      Core.Bootstrap.mapWith placing pascal keys Mn independent sublinks stored shown
    if timed then stamp "what keeps its entered facts" keys.length
    let whole := Task.spawn fun _ => if let some b := boot then Core.Serve.storedMap b.model sch enters else mapOver stored
    let mapping := Task.spawn fun _ => if let some b := boot then Core.Serve.shownMap b.model sch enters else mapOver fts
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
    let kindR : Verbalization.BReading := ⟨["Object", "Type"], [(["is", "of"], [], ["Object", "Kind"])], []⟩
    let reflect : List Verbalization.Obj :=
      declDom.map (fun (n, d) => .fact belongsR [" ".intercalate n, d]) ++
        (if boot.isSome then [] else
          (Core.subtypePairs objs.toList).eraseDups.map
            (fun (a, b) => .fact subR [" ".intercalate a, " ".intercalate b]) ++
          (Core.Bootstrap.kindFacts objs.toList).map fun f => .fact kindR f.2)
    let (owing, refusing) := (owes.get, refuses.get)
    let warning := owing.map (fun (s, d) => (d, told s)) ++ refusing
    let playerOf : String → Nat → String := fun ft k =>
      (((fts.find? (·.1 == ft)).bind (·.2[k]?)).map (" ".intercalate ·)).getD "object"
    -- but the facts that declare alternate readings, which stand with the loose ones (Core.Worded)
    let (alternates, structural) := ((boot.map (·.facts)).getD []).partition Core.Worded.isAlternate
    loose := Core.Worded.ordered (loose ++ alternates)
    let bootFacts := (boot.map fun _ => structural ++ Core.Serve.dutyTexts dsch playerOf warning).getD []
    let reflRead := (reflect.filterMap readFact).map Prod.fst ++ bootFacts
    IO.println s!"the schema's own facts: {reflect.length + bootFacts.length}, read: {reflRead.length}"
    -- each role an entity type plays filed under that type and each of its supertypes (Core.Serve.Filing), where the
    -- store holds the instance-of fact type
    let valueTypes : List Words := objs.toList.filterMap fun o => match o with | .valueType n => some n | _ => none
    let fl := if let some b := boot then Core.Serve.inputFiling b.model P (ik.getD "")
      else Core.Serve.filing ik fts P sublinks valueTypes independent
    if timed then stamp "the filing" fl.length
    -- the facts said, each value of the .env masked replaced by its text (unmaskEnv), but a value of an object type
    -- stored through a Function: that one stays masked, and the store takes it sealed (env:seal)
    let aliases := if let some b := boot then b.model.aliases
      else nm.list.flatMap fun (r, k) => (Core.Bootstrap.referredBy r.words).map (·, k)
    let ftIds := fts.map Prod.fst
    let resolved := referring (factTypeNouns sublinks).contains (Core.Serve.resolveEvent ftIds aliases)
      (readings.filterMap Prod.snd)
    let (specific, claims) := specificFacts objs.toList fl ftm (valueTypes.filter (!independent.contains ·)) (ik.getD "") resolved
    unless claims.isEmpty do IO.println claims
    -- a fact that the readings say and the schema carries too, as whose a state machine is, stands once
    let said00 := resolved.map Prod.fst ++ specific ++ Core.Serve.Install.fresh (fun f => f.1 ++ "	" ++ f.2.headD "") (resolved.map Prod.fst) reflRead
    let sealedNs : List String := said00.filterMap fun f =>
      if f.1 == "ObjectTypeIsStoredThroughFunction" then f.2.head? else none
    let envB := envBytes
    let open_ (f : Core.Fact) : Core.Fact :=
      let sealedAt : List Nat := match fts.find? (·.1 == f.1) with
        | some (_, ns) => (ns.mapIdx fun i n => (i, " ".intercalate n)).filterMap fun (i, n) =>
            if sealedNs.contains n then some i else none
        | none => []
      (f.1, f.2.mapIdx fun i v => if sealedAt.contains i then v else unmaskEnv envB v)
    let said0 := if envB.isEmpty then said00 else said00.map open_
    refuseOpen nm as dk sp vals' po jr said sch.rules fts said0
    if timed then stamp "the facts said" said0.length
    -- the fact types the .env's facts are of, named and counted and never valued: a secret the .env states as a
    -- value of an object type not stored through a Function is stored as it is said
    if !envB.isEmpty then
      let envFts := (said00.filter fun f => f.2.any fun v => (v.splitOn "⟦env:").length > 1).map (·.1)
      IO.println s!"env: the facts it says are of {envFts.eraseDups.map fun k => s!"{k} ({envFts.count k})"}"
    -- each machine the facts said declare, as a write takes it (Core.Serve.Machine): a Transition's trigger read as
    -- the fact type whose reading its Event Type names, at the role the machine's object type or a supertype plays
    let machines := Task.spawn fun _ => if cur != "" && passed != "" && ik.isSome then
        if let some b := boot then
          -- The machine declarations are application facts. They accompany
          -- the structural rows when the generated server is reopened.
          Core.Serve.inputMachines { b.model with controls := said0 } sch
        else Core.Serve.machinesOf sch.rules said0 fts (Core.Serve.resolveEvent ftIds aliases)
      else ([], [])
    -- What is said is the store's first write (Core.Serve.saidF): its players
    -- are filed and its triggers move the instances they name. Derivations can
    -- supply a witness even when no witness was asserted.
    let saidOnce := Task.spawn fun _ => Core.eraseDupsH said0
    -- the facts by their fact type, gathered once: a declaration is read from some of forty of them
    let saidOf : Std.HashMap String (List (List String)) := said0.foldr (fun f h => h.insert f.1 (f.2 :: h.getD f.1 [])) {}
    let owned := Task.spawn fun _ => Core.Serve.ownedBy (Core.Serve.machineFacts sch.rules said0)
      (saidOf.getD Core.Serve.statedMachine.ft [])
    let rowsOf (k : String) : List (List String) := if k == Core.Serve.statedMachine.ft then owned.get else saidOf.getD k []
    -- the facts said as app:said answers them, a constant; but a value of the .env still masked is read and sealed by
    -- the host as the store takes it (env:seal), and the census never holds it
    let envAt (o n : Nat) : Core.Form :=
      .comp (.prim "env:seal") (.const (.q [.a (envFile.getD ""), .a (toString o), .a (toString n)]))
    let sealing := fun f : Core.Fact => f.2.any fun v => (envRef v).isSome
    -- the facts, those with no such value said by plain
    let sayBy (value : Nat → Nat → Core.Form) (plain : List Core.Fact → Core.Form) (facts : List Core.Fact) :
        Core.Form :=
      let (sealedFs, plainFs) := facts.partition sealing
      if sealedFs.isEmpty then plain facts else
      .comp (.prim "concat") (Core.listF [plain plainFs, Core.listF (sealedFs.map fun f =>
        Core.listF (.const (.a f.1) :: f.2.map fun v => match envRef v with
          | some (o, n) => value o n
          | none => .const (.a v)))])
    let constant := fun fs : List Core.Fact => Core.Form.const (Core.popObj fs)
    let say := sayBy envAt constant
    let whole := whole.get
    let mapping := mapping.get
    if timed then stamp "the maps" (whole.places.length + mapping.places.length)
    if let some why := Core.Bootstrap.membershipFault mapping.group fts sublinks then
      throw (IO.userError s!"the memberships cannot be read back, so no store is made: {why}")
    let ix := Core.Sql.namesIx (Core.Sql.placesOf (whole.placed stored))
    -- the verbs served (Core.Serve), over the fact types the store holds
    let held := whole.places.map (·.ft)
    -- where an entity plays its roles: each noun's names to its top type's, and each top type's roles
    -- A named objectification is identified by its tuple. A bare id
    -- cannot supply its participants.
    let nested := (Core.objectified objs.toList).map Prod.snd
    let refsOf := if ik.isNone then [] else
      (Verbalization.primitiveNouns objs.toList).filter fun n =>
        !nested.contains n && (independent.contains n || !valueTypes.contains n)
    let nouns := Core.eraseDupsH (fts.flatMap (·.2) ++ refsOf)
    let pl : Core.Serve.Plays := {
      tops := nouns.flatMap fun n => [(String.join n, String.join (top n)), (" ".intercalate n, String.join (top n))]
      roles := fts.flatMap fun x => x.2.mapIdx fun i n => (String.join (top n), x.1, i + 1) }
    if timed then stamp "plays" pl.roles.length
    -- how synthesize speaks and checks an entity: each fact type's reading as it is said, the deontic schema, and
    -- each obligation no constraint states, by the nouns it names
    let rd := if let some b := boot then Core.Publication.speech b.model
      else Id.run do
      let mut seen : Std.HashSet Verbalization.BReading := {}
      let mut out : Array (String × String × List String × String × List String) := #[]
      let mut i := 0
      for r in ds do
        if !seen.contains r then
          seen := seen.insert r
          let u := r.unbind
          out := out.push (Core.nameAt nm r i, " ".intercalate u.head,
            u.mids.map (fun m => " ".intercalate (m.1 ++ m.2)), " ".intercalate u.tail,
            (Core.Join.nounsOf r).map (" ".intercalate ·))
        i := i + 1
      return out.toList
    if timed then stamp "speech" rd.length
    -- an obligation that gives none of the constraints that warn is for a judgment
    let judged := owing.filterMap fun (s, d) => if Core.Contribution.gives d then none else some s
    let named := nounsSaid (Std.HashSet.ofList nouns) (nouns.foldl (fun m n => max m n.length) 0)
    let ob := judged.flatMap fun s => (named s).map (·, s)
    let ns := Core.Serve.tnames sch playerOf refusing
    let says : Core.Serve.Says :=
      { rd := rd, D := dsch, dns := Core.Serve.tnames dsch playerOf warning "deontic ", ob := ob }
    IO.println s!"synthesize: {rd.length} readings, {judged.length} obligations only a judgment settles"
    if timed then stamp "obligations" says.ob.length
    let nestedFacts : List Core.Fact := (Core.objectified objs.toList).filterMap fun (r,n) => do
      let k ← Core.ftKeyIn nm r
      return (Core.Publication.objectifies, [" ".intercalate n, k])
    let (ms, unread) := machines.get
    IO.println (s!"machines walked: {ms.length}, with {(ms.map (·.steps.length)).foldl (· + ·) 0} Transitions; " ++
      s!"Transitions whose source, target or trigger is not read: {unread.length}" ++
      String.join (unread.map (", " ++ ·)))
    let A : Core.Serve.App := if let some b := boot then
      { Core.Serve.replayApp { b.model with controls := b.model.controls ++ nestedFacts } sch ms (some says) enters mapping whole
          (Core.Serve.readPlaces b.model sch said00) with
        ns, sealed := sealedNs }
      else
      { S := sch, P := P, ns := ns, names := held,
        pl := pl, ik := ik.getD "", fl := fl, up := Core.Membership.linksOf sublinks, cur := cur,
        ms := ms, tabs := mapping.tables, pages := mapping.pages fts,
        independent := independent.map (" ".intercalate ·),
        references := refsOf.map (" ".intercalate ·),
        fts := fts.map fun x => (x.1, x.2.map fun n => " ".intercalate n), says := says, sealed := sealedNs,
        passed := passed, enters := enters }
    let updates ← IO.ofExcept ((updatesOf sch warning).mapError IO.userError)
    let A := { A with signed := Core.Actor.rolesOf said0, calls := Core.Calls.activations rowsOf A, updates }
    let A := if boot.isSome then A else
      A.withRoles (Core.Serve.filing ik fts ((ik.getD "", 2) :: held.map (·, 0)) sublinks valueTypes independent)
    let saidRead := saidOnce.get
    IO.println (s!"facts said, read: {said0.length + loose.length}; each once: {saidRead.length + loose.length}; " ++
      s!"filed roles: {fl.length}")
    let sealedFs := saidRead.filter sealing
    if !sealedFs.isEmpty then IO.println s!"env: {sealedFs.length} facts said hold a value the store takes sealed"
    let ftNames : Std.HashSet String := fts.foldl (fun h x => h.insert x.1) {}
    let unplanned := Core.eraseDupsH ((saidRead.filter fun f => !ftNames.contains f.1).map (·.1))
    if !unplanned.isEmpty then
      IO.println s!"facts said of fact types with no place: {unplanned.length}, of them {unplanned.take 8}"
    if timed then stamp "the app" A.enters.length
    -- what this compile leaves of itself for the next, beside the rest: its parts and the facts it said (Core.Install)
    let everySaid := said00 ++ loose
    -- the compile before is read by now, the facts of the schema are read back and the readings told of, and nothing else
    -- runs beside this
    join
    if let some t := earlier then discard (IO.wait t)
    if let some t := taken then discard (IO.wait t.reading)
    let (boot, everySaid, said00, A, whole, stored) ← keep (boot, everySaid, said00, A, whole, stored)
    let planned ← beside (planReport A whole mapping stored fts (dump == some "reach"))
    let ddl := Task.spawn fun _ => storeDDL whole stored A
    let footing := Task.spawn fun _ => boot.map fun b => Core.Serve.Install.Footing.of (Core.Worded.primary b.model) b.program
    let nowSide := Task.spawn fun _ => footing.get.map (·.side everySaid ddl.get)
    let listed (ps : List Core.Fact) : Task String := Task.spawn fun _ => factsText ps
    let saidText := listed (if installs then said00 else [])
    let schemaText := listed (if installs then structural else [])
    -- the data type of an object type, its own or its nearest supertype's, is a number where the metamodel says so
    let numeric := (rowsOf "ConceptualDataTypeIsInDataTypeGroup").filterMap fun
      | [d, "numeric"] => some d
      | _ => none
    let typed : Std.HashMap String String := objs.toList.foldl (fun t o => match o with
      | .dataType n d => t.insert (" ".intercalate n) d
      | _ => t) (Std.HashMap.ofList ((rowsOf "ObjectTypeHasConceptualDataType").filterMap fun
        | [n, d] => some (n, d)
        | _ => none))
    let numberTypes := fun (n : String) =>
      let w := n.splitOn " "
      ((w :: Core.Join.ancestorsIn sublinks sublinks.length [w]).findSome? fun x => typed[" ".intercalate x]?).any
        numeric.contains
    -- Sources, owed calls and federated documents all use the same primary role bindings.
    let callModel := Core.Calls.model A whole.places (boot.map (·.model.schema)) aliases numberTypes
    let A := { A with
      briefs := (rowsOf "FactTypeIsForACallAlone").filterMap (·.head?.bind callModel.name)
      counted := (boot.map fun b => numberedIn b.model mapping A typed).getD []
      told := (boot.map fun b => Core.Serve.givenIn playerOf (refusing ++ warning) (b.model.judged sch dsch)).getD [] }
    -- what is asked for further on and takes long enough to be worked out beside it
    let parts := Task.spawn fun _ => formedOf "part" Core.Parts.Part.definitions (Core.Parts.ofModel A.whole ++ Core.Serve.judgeParts A)
    let installed := Task.spawn fun _ => Core.Serve.Install.serves A
    let steps := Task.spawn fun _ =>
      let impact := Core.impactOf A.whole (A.ik :: A.cur :: A.passed :: A.places.map Prod.fst)
      let backward : Core.Serve.Abduction.Over := { m := mapping, fts, A, impact }
      (sideBySide 100 backward.steps backward.plans).flatten
    let connOf (fn fed : String) := (Core.Calls.connection rowsOf fn fed).getD ""
    let (specs, unresolved) := fetchSpecs rowsOf callModel fts
    -- what rules alone give is not read, and the rest of a page is
    let placed := Std.HashSet.ofList A.places
    let ruled := specs.flatMap fun s => (s.yields.filter fun y => !placed.contains (y.1, y.2.length)).map fun y =>
      s!"{s.src}: {y.1}, which takes no input"
    let specs := specs.map fun s => { s with yields := s.yields.filter fun y => placed.contains (y.1, y.2.length) }
    let calls := Core.Calls.plans callModel rowsOf A
    let migrated := migrationsOf A callModel.name rowsOf
    for line in migrated.2 do IO.println s!"migration: {line}"
    let views := Core.Rest.compile rowsOf fts callModel connOf
    let modes := (boot.map (·.model.modes)).getD []
    let refreshing := Core.Fed.refreshes A modes
    let reads := specs.map Core.Fed.compile ++ Core.Rest.reads views held refreshing fun ft =>
      (modes.lookup ft).any (·.startsWith "semi-derived")
    fetchedDenials (dump == some "open") sch.rules (reads.flatMap (·.spec.yields.map (·.1))).eraseDups
    let keyOf := fun r => (Core.resolveIn nm as r).map (·.1)
    let design := let objs := objs.toList; Task.spawn fun _ => designRows objs fts sch.ucs keyOf dk sch.rules
      (sch.aggs.map (·.head) ++ cs.fns.filterMap (keyOf ·.r) ++ filledIn callModel.name rowsOf [A.ik, A.cur, A.passed]) said0
    if timed then stamp "effects" (calls.length + reads.length)
    IO.println s!"effects: {calls.length} connected Functions, {views.length} federated object types"
    let short := Task.spawn fun _ => Core.Calls.unfilled callModel rowsOf A calls
    let notRead := ruled ++ reads.flatMap fun r => r.unread.map (r.spec.src ++ ": " ++ ·)
    IO.println (s!"sync: {reads.length} Sources, {(reads.filter (·.spec.registered)).length} read through a " ++
      s!"registered Fetcher; {unresolved} yields of a fact type the store does not hold; {A.reads.length} fact types " ++
      s!"are given by what is read alone; not read: {notRead}")
    -- A local command performs its calls and updates. A page may owe a call but cannot echo the
    -- documents just fetched as remote updates. Recording a response or receipt never re-enters either.
    -- what an answer gives is entered as a page is, where it gives no fact that rules alone conclude
    let answers := fun (s : Core.Calls.Spec) =>
      if s.base.yields.all fun y => placed.contains (y.1, y.2.length) then
        refreshing (s.base.yields.map (·.1)).eraseDups else []
    let hooks := Task.spawn fun _ => Core.Calls.effectsF callModel calls held (Core.Calls.request callModel) answers
    -- The imported metamodel has a User. Only an app declaration or an
    -- actual role played by User brings it into this app's discourse.
    let appUsers := said.any fun (s, o) => appSentences.contains s && match o with
      | .entityType n _ => n == ["User"]
      | .subtype a b => a == ["User"] || b == ["User"]
      | .factType r _ | .readings r _ _ | .fact r _ => (Core.Join.nounsOf r).contains ["User"]
      | _ => false
    let effects := Core.Form.comp (.prim "concat") (.pair (.prim "app:calls") (Core.Rest.effectsF views held))
    let armed := !calls.isEmpty || !views.isEmpty
    -- Preserve the boundary between the application's input vocabulary
    -- and the declarations used to describe it. An imported declaration
    -- does not become an input just because a package repeats its text.
    let entities := said.toList.filterMap fun (s,o) => do
      guard (appSentences.contains s && !coreSentences.contains s)
      let .entityType n _ := o | none
      return " ".intercalate n
    let reserved := declaredBy said coreSentences ++ reservedOf (boot.toList.flatMap (·.model.modes)) rowsOf
    let types : List Core.Fact := said.toList.filterMap fun (_,o) => do
      let .dataType n t := o | none
      return ("ObjectTypeHasConceptualDataType", [" ".intercalate n, t])
    let metadata := said0.filter fun (k,_) =>
      Core.SurfacePlan.fields.contains k
    let privateDesign := said00.any fun f =>
      (Core.Publication.extra.contains f.1 || Core.Bootstrap.machineRelations.contains f.1) &&
      f.2.any (·.contains "⟦env:")
    -- The text describes a compiled derivation, not a trace of a particular proof.
    let rulesIn := Core.byKey Core.Join.JRule.head sch.lv
    let sourceRules := Task.spawn fun _ => said.toList.filterMap fun (sentence, o) => do
      guard (appSentences.contains sentence && !coreSentences.contains sentence &&
        !sentence.contains "⟦env:")
      let .drule .. := o | none
      let (_, rule) ← jr o
      let hidden := fun k => (A.fts.lookup k).any (·.any sealedNs.contains)
      guard ((rulesIn.getD rule.head []).contains rule && !hidden rule.head && !rule.legs.any (fun leg => hidden leg.ft))
      return (rule, sentence)
    let index := boot.toList.flatMap fun b => Core.Publication.explainable b.model A
    if timed then stamp "explainable" index.length
    let sourceRules := sourceRules.get
    if timed then stamp "source rules" sourceRules.length
    let wording := Core.Publication.wording index sourceRules
    if timed then stamp "wording" wording.length
    let publication := (Core.Publication.project A (declaredBy said appSentences) entities reserved appUsers
      (!armed && reads.isEmpty && !privateDesign) ++ nestedFacts ++ types ++ metadata ++ wording ++
      said0.filter (·.1 == Core.Publication.storedThrough)) |> Core.eraseDupsH |>.mergeSort Core.Bootstrap.leRow
    if timed then stamp "publication" publication.length
    if let some out := service then
      let some b := boot | throw (IO.userError "a service requires a bootstrapped application")
      if privateDesign then throw (IO.userError "a publication declaration depends on private environment values")
      IO.ofExcept (Core.Publication.validation b.model publication)
      let design := (said0.filter fun f =>
        Core.Bootstrap.machineRelations.contains f.1 || Core.SurfacePlan.relations.contains f.1).eraseDups.filter
        (!b.facts.contains ·)
      out.putStrLn (← programText b (design ++ publication))
      return 0
    -- the lists that a person enters facts in are led to while they are empty too
    let mapping := { mapping with
      takes := Core.Publication.taken mapping fts A publication
      values := valueTypes.filter (!independent.contains ·) }
    let edits := fun (_ : Unit) => Core.Publication.editPlan mapping fts A publication
    let moments := Task.spawn fun _ => Core.FieldDesign.moments (A.S.lits ++ publication) (A.fts.flatMap Prod.snd)
    let rules ← if boot.isSome then IO.ofExcept (Core.Publication.notes index publication)
      else pure (sourceRules.map fun (r, s) => (r.head, Core.Publication.laid r s))
    if timed then stamp "notes" rules.length
    let targets := boot.toList.flatMap fun b => Core.Serve.targetsOf b.model
    let serve : List (String × (Unit → Core.Form)) := (Core.Serve.verbs A targets).map fun (k, v) =>
      if k == "actions" then (k, fun _ => Core.Serve.Commands.actionsFor A moments.get)
      else if k == "declarations" then
        let available := if privateDesign then Core.SurfacePlan.relations else Core.Publication.extra
        let extras := available.filter held.contains
        (k, fun _ => Core.Publication.declarations extras publication)
      else if armed && ["assert", "create", "replace", "retract"].contains k then
        (k, fun _ => Core.Calls.afterF (v ()) (.prim "app:effects"))
      else (k, v)
    for b in boot do
      unless Core.Serve.speakable b.model do throw (IO.userError "a reading does not visit its roles, so no store is made")
    let spoken : List (String × (Unit → Core.Form)) := boot.toList.flatMap fun b =>
      [("say", fun _ => Core.Serve.sayOver (Core.Serve.widest b.model) (.prim Core.Worded.sayings)), ("consequences", fun _ => Core.Serve.consequencesF b.model)]
    let paged := Task.spawn fun _ => Core.Serve.Resource.plans mapping fts
    let resource := Task.spawn fun _ => resourceOf A mapping fts ms boot.isSome entities rules paged.get
      (publication ++ said0.filter (·.1 == Core.Bootstrap.refMode))
    -- each verb, formed where it is written (Share.rowsOf)
    let more : List (String × (Unit → Core.Form)) :=
      if reads.isEmpty then [] else [("sync", fun (_ : Unit) => Core.Fed.syncF reads held)]
    let served : List (String × (Unit → Core.Form)) := serve ++ spoken ++
      [("explain", fun (_ : Unit) => Core.Serve.Abduction.explainF A),
       ("resource", fun (_ : Unit) => resource.get),
       ("navigate", fun (_ : Unit) => Core.Serve.navigateWith (Core.SurfacePlan.resolve said0)),
       ("panes", fun (_ : Unit) => Core.PaneProgram.verb), ("submit", fun (_ : Unit) => Core.Serve.Commands.submit A moments.get)] ++ more
    let apart := Core.Sql.apartIn whole.top whole.own whole.group stored
    IO.println (s!"store: {whole.tables.length} tables, {whole.places.length} fact types with a place, names apart: " ++
      s!"{apart}")
    stamp "the store's places" whole.places.length
    unless apart do reportNames whole stored
    -- the app's DEFs, each formed and written on its own (Core.Share)
    let verbDefs : List (String × (Unit → V)) := served.map fun v => ("verb:" ++ v.1, fun _ => (v.2 ()).toV)
    -- what the host applies under its key to a value stored through a Function, and where the package is, whose .env may
    -- hold that key
    let through := said00.filter fun f => f.1 == "ObjectTypeIsStoredThroughFunction"
    let ofHost : Core.Publication.Definitions :=
      (if through.isEmpty then [] else [("hook:write", fun (_ : Unit) => (Core.Serve.throughF through).toV)]) ++
      (home.toList.map fun p => ("app:package", fun (_ : Unit) => (Core.Form.const (.a p)).toV))
    let initDefs : Core.Publication.Definitions := installed.get ++ ([
        ("app:init_db", fun _ => (Core.Sql.initF ddl.get).toV),
        ("app:plain", fun _ => (Core.pieces (saidRead.filter fun f => !sealing f)).toV),
        ("app:said", fun _ => (Core.Form.comp (Core.Serve.saidF A)
          (sayBy envAt (fun _ => .comp (.prim "concat") (.pair (.prim "app:plain") (.prim Core.Loose.name))) saidRead)).toV),
        ("app:sealed", fun _ => (sayBy (fun o n => .const (.a s!"⟦env:{o}:{n}⟧")) constant sealedFs).toV),
        ("app:carry", fun _ => carryOf A migrated.1),
        ("app:prompts", fun _ => (Core.Form.const (Core.Serve.promptsOf saidRead)).toV),
        ("app:skills", fun _ => (Core.Form.const (Core.Serve.skillsOf saidRead)).toV),
        ("app:init", fun _ => (Core.Serve.initF A (.prim "app:said")).toV),
        ("app:broken", fun _ => (Core.Serve.brokenF A).toV),
        ("app:unmet", fun _ => (Core.Form.comp (.prim "cat")
          (.pair (.const (designV design.get)) (Core.Serve.unmetF A))).toV)] : Core.Publication.Definitions)
    let refreshed := refreshing (reads.flatMap (·.spec.yields.map (·.1))).eraseDups
    let page := Core.Fed.refreshF refreshed
    let ingest := if calls.isEmpty then page else Core.Calls.afterF page (.prim "app:calls")
    let internal : List (String × Core.Form) :=
      (if !armed && reads.isEmpty then [] else [("app:assert", Core.Serve.enterF A)]) ++
      (if !armed then [] else [("app:claim", Core.Serve.claimF A), ("app:effects", effects)]) ++
      (if reads.isEmpty then [] else [("app:ingest", ingest)]) ++
      [("route:verbs", Core.Serve.anyAppF (served.map (·.1)))]
    -- the words of the fact types, held apart, with what the next compile takes changed ones by (Core.Worded)
    let rows := Task.spawn fun _ => Core.Serve.Commands.probes mapping fts (some A) A.names aliases
    let worded := wordedBy boot rows A.names (taken.map (·.reading))
      ((raws.toList.map (·.1)).filter fun s => declaring.contains s && saysAlternates s)
    let stated ← savedBeside path made footing nowSide loose said00 structural (worded.map (·.2.2)) (.mk fun _ => .of S wordings.others objs)
    let source := Core.Change.sourceOf A sourceRules
    let first : Core.Publication.Definitions := Core.Publication.stores whole stored A ix (served.map (·.1))
    let items := formedOf "change" Core.Change.Item.definitions source.items ++ parts.get
    let last : Core.Publication.Definitions := source.following ++ Core.Change.kindsOf A ++
      (if armed then [("app:calls", fun (_ : Unit) => hooks.get.toV)] else []) ++
      ofHost ++ initDefs ++ Core.Serve.judges A ++
      (Core.Serve.Abduction.written.map fun (k, f) => (k, fun (_ : Unit) => (f steps.get).toV)) ++ verbDefs ++ Core.Publication.controls mapping fts A appUsers armed aliases edits
        (fun _ => paged.get) (fun _ => Core.Serve.Commands.accessOver mapping fts worded.get.1 A.ik appUsers (.prim Core.Worded.spellings)) ++
      (internal ++ Core.Serve.routeDefs).map fun (p : String × Core.Form) => (p.1, fun (_ : Unit) => p.2.toV)
    IO.println s!"what breaks the metamodel's constraints over schemas: {design.get.map fun (s, ks) => (ks.length, s)}"
    unfilledSections short.get
    planned
    let h ← IO.FS.Handle.mk path .write
    let size ← IO.mkRef 0
    let put := fun (s : String) => do size.modify (· + s.utf8ByteSize); h.putStr s
    let copy := fun (b : ByteArray) => do size.modify (· + b.size); h.write b
    let readNow ← match earlier with
      | some t => pure t
      | none => IO.asTask readBefore
    let change := Task.spawn fun _ => changeFrom (was.map (·.2)) readNow.get nowSide.get
    stamp "what is to be written" (first.length + items.length + last.length)
    let (nbytes, w, index) ← writeProgram first last items (← IO.ofExcept formsThen.get) cut put copy stamp
    let steps := steps.get
    IO.println (s!"explain: {steps.length} ways back from the {(steps.map (·.head)).eraseDups.length} fact types " ++
      s!"that can follow from events, {(steps.map (·.sql.length)).sum} bytes of statements")
    let looseAt ← size.get
    let _ ← writeDefs worded.get.2.1 0 put
    let factsAt ← size.get
    let _ ← writeDefs (looseDef loose) 0 put
    h.flush
    stamp "the definitions printed" nbytes
    IO.println s!"wrote {w.said} DEFs and {w.forms} forms of theirs, {nbytes} bytes, to {path}"
    if w.taken.size != 0 then IO.println s!"of them {w.taken.size} as the compile before wrote them"
    IO.println s!"rules that say no leg: {(sch.rules.filter fun r => !r.legs.any (!·.neg)).length}"
    if service.isNone then IO.FS.writeFile (path ++ ".ddl") ("".intercalate (ddl.get.map (· ++ ";\n")))
    -- what this compile says, from which the next one reads it back, and the change from the one before (Core.Install)
    if let some now := nowSide.get then
      let bytes ← IO.FS.readBinFile path
      let by_ ← writtenBy
      let kept ← IO.asTask do
        let mark := s!"{by_}\t{looseAt}\t{digestTo bytes looseAt}"
        IO.FS.withFile (path ++ ".kept") .write fun h => do for l in { index.get with mark }.text do h.putStr l
      writeAccount (path ++ ".said") (fields ++ [("reads", Lean.toJson now.mark),
          ("program", Lean.toJson (programDigest bytes looseAt)), (Core.Loose.name, Lean.toJson looseAt),
          ("facts", Lean.toJson factsAt), ("state", Lean.toJson (← IO.ofExcept stated.get))])
        (("loose", factsText loose) :: sentences () ++
         [("entered", (Lean.toJson (A.enters.map fun d => (d.ft, d.mark))).compress), ("said", saidText.get), ("schema", schemaText.get)])
      IO.ofExcept (← IO.wait kept)
      if servedNow.isSome then
        let (saidBefore, again, planned) ← IO.ofExcept change.get
        if timed then stamp "the compile before" saidBefore.length
        for note in unruledNote saidBefore now.said do IO.println note
        unless again.isEmpty do IO.println s!"given by a read before and by rules now, so what was read is left behind: {", ".intercalate again}"
        match planned with
        | .error why =>
          IO.println s!"install: the store is built from the start: {why}"
          -- the facts carried into it are told apart by the same constraints
          let h ← IO.FS.Handle.mk (path ++ ".install") .write
          let _ ← writeDefs [Core.Serve.Install.unruledDef (Core.Serve.Install.unruled saidBefore now.said),
            Core.Serve.Install.rederivedDef again] 0 h.putStr
          h.flush
        | .ok p =>
          if timed then stamp "the change" p.adds.length
          IO.println (s!"install: {p.steps.length} statements change the tables; {p.adds.length} facts said, " ++
            s!"{p.drops.length} withdrawn; {p.heads.length} fact types derived anew; new constraints asked: {p.asks}")
          let h ← IO.FS.Handle.mk (path ++ ".install") .write
          let player := fun k i => ((A.fts.lookup k).bind (·[i]?)).getD "object"
          let defs := Core.Serve.Install.definitions A.ik player (say ∘ List.map open_) p
            (Core.Serve.Install.awaiting A.S A.ns p.heads) again
          let _ ← writeDefs defs 0 h.putStr
          h.flush
  if early then printOut ended.get else ending
  for l in ← saidLast.get do IO.println l
  return 0

/-- Service documents go to stdout. Keep all compiler diagnostics separate. -/
def main (args : List String) : IO UInt32 := do
  if let ["--service-readings", pkg] := args then
    unless ← (System.FilePath.mk pkg / "package.json").pathExists do
      throw (IO.userError "expected an application package for --service-readings")
    let out ← IO.getStdout
    return ← IO.withStdout (← IO.getStderr) (censusMain [pkg] (some out))
  if let ["--ask", served] := args then
    IO.println (← Census.replyTo served (← (← IO.getStdin).readToEnd)).compress
    return 0
  if let ["--say", served] := args then
    let said := (Lean.Json.parse (← (← IO.getStdin).readToEnd)).bind (Lean.fromJson? (α := List String))
    IO.println (← Census.factsIn served (← IO.ofExcept said)).compress
    return 0
  try censusMain args
  catch e =>
    (← pending.get)
    throw e
