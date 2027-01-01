/-
The paper's Proposition 1 (Canonicalization of admitted readings), with the round trip proved rather than cited.

Part A is the algebra of the proposition, for any parse, compile and verbalize: the round trip (re-parsing what a
compiled object verbalizes to compiles back to that object) is the one property it needs, and from it
nf = verbalize ∘ compile ∘ parse is idempotent and nf(r) ∼ r for the kernel equivalence of compile ∘ parse. This
is the step the paper's proof takes from NORMA.

Part B is a model of the admitted families, in the surface forms of the reader's grammar (readings/forml2-grammar.md),
and the proof of that round trip for it:
  - object types: an entity type and its reference mode, or with none (a subtype identified as its supertype is), a
    value type and the data type of its values ("The data type of Claim is text"), a subtype, mutually exclusive
    subtypes, and Halpin's objectification of a fact type, an object type whose instances are its facts, said with the
    reading the fact type is declared in between double quotes (`Constraint Span objectifies "Constraint spans Role"`),
    of which the lexer makes the word "objectifies" and the opening quote one keyword and the closing quote another;
  - elementary fact-type readings of any arity, asserted or derived, whose roles after the first may bind an
    adjective with NORMA's hyphen ("Value Range has lower- Bound");
  - a quantifier before the second role of a binary reading: uniqueness (at most one, exactly one), mandatory (at least
    one, some) and frequency (at most n, at least n, at least n and at most m), the role's noun said after the adjective
    the role binds, bare, as NORMA verbalizes it ("Each Value Range has at most one lower Bound"), an adjective said
    with its hyphen read bare;
  - uniqueness over a combination of roles ("Each A, B combination occurs at most once in the population of …"), and
    NORMA's wording of it ("In each population of …, each A, B combination occurs at most once"; parse_inEachForm);
  - Halpin and Curland's For-each wording of a uniqueness or mandatory, for roles other than a reading's first: the
    nouns of the roles it spans listed, "and" before the last, then the reading with "that" before each of those nouns
    and a quantifier, or "some", before the other's ("For each Reading, at most one Fact Type has that Reading";
    "For each A and B, that A has at most one C for that B");
  - the eight ring constraints said after a reading ("Job blocks Job is irreflexive"), and an irreflexive or acyclic one
    said of its noun, as Halpin and NORMA verbalize them, another wording of the same constraint ("No Job blocks
    itself", "No Job may cycle back to itself via one or more traversals through Job blocks Job"; parse_itselfForm,
    parse_cycleForm), and a symmetric, asymmetric, transitive or intransitive one said with subscripts, its
    antecedents first ("If Job1 blocks Job2 then it is impossible that Job2 blocks Job1"; parse_ifRingForm);
  - a value constraint ("The possible values of Severity are 'error', 'warning', 'info'");
  - exclusion, exclusive-or and inclusive-or over clauses of one subject ("For each X, at most one of the following
    holds: that X …; that X …"), and over the roles one or two For-each nouns play in fact types of any arity, each
    clause saying each of those nouns with "that" and each other role with "some" or "that" ("For each Person, at most
    one of the following holds: that Person reviews some Paper; that Person writes some Paper");
  - facts said together, "and" between each two, under "It is impossible that", Halpin and Curland's negative
    verbalization of a join, or "It is forbidden that", a prohibition of the facts ("It is forbidden that API Response
    names Data Provider and API Response is answered by API Product"), where no reading of them says the word "and";
    a role among them may be said "more than one" before its noun, and then one "the same", as their negative
    verbalization of a uniqueness says it ("It is impossible that the same Object Type is of more than one Object
    Kind"); a constraint said under "It is forbidden that" is read as the forbidden constraint, since its sentence
    says a token no fact says (parseConj_constraint);
  - Halpin and Curland's statement of a role no uniqueness constrains, facts under "It is possible that", "and that"
    between each two, each with a role said "more than one" ("It is possible that some Observation is of more than one
    Fact and that more than one Observation is of the same Fact"), a clause of a ring fact type opening "for some" and
    the noun it binds, which its fact says "that", as NORMA says one ("It is possible that for some Domain1, more than
    one Domain2 uses that Domain1");
  - rules: a consequent reading "if", or "if and only if", its antecedents, joined by "and", each said or denied: "it is
    not true that" before it, or "no" before its first noun, which gives that role a variable of its own, no value of
    which makes the antecedent a fact (`no Status is initial in that State Machine Definition`). A subset or equality
    constraint and a derivation rule are this one family, with no mark in the sentence: whether a rule fills or rejects
    is its consequent fact type's (derived or asserted), as LambdaHost.Finiteness proves. "If some A p some B then that
    A q that B" is another wording of the rule "A q B if A p B", parsing to that rule, and a rule bound to its variables
    said antecedents first, as Halpin verbalizes a subset ("If some A p some B and that A r some C then that A q that
    C"), is another wording of the rule said consequent first, parsing to it (parse_ifThen), as is one said after "For
    each" and its first noun, as NORMA verbalizes a constraint over a role path ("For each A, if that A p some B and
    that A r some C then that B is less than that C"; parse_forEachIf);
  - join subsets and equalities: two atoms or more, "and" between each two, then "if", or "if and only if", and
    antecedents as a rule's, Halpin's subset and equality constraints between two join paths ("Person works for some
    Company and that Company is located in that City if Person lives in some City"); said antecedents first ("If some
    Person lives in some City then that Person works for some Company and that Company is located in that City"), a
    join subset parses to itself said consequent first (parse_ifThenJ);
  - a deontic modality over any constraint ("It is obligatory that", "It is forbidden that").
A sentence is a list of tokens: a keyword phrase is one token, and a quoted literal and a reference mode each one, as
the reader's lexer makes them; the lexical condition of Definition 4 (a declared name holds no formal item) is what lets
the lexer do so. The family is chosen by the keywords alone; a reading's nouns and predicate text are told apart by a
segmentation, and the proof holds for any segmentation with three properties: a well-formed reading's words split back
into it, a noun followed by text splits back into that noun and that text, and text, if any, followed by words that open
with a noun splits back into that text and those words.

Part D gives a fact type its alternate readings: each visits the fact type's roles in its own order with its own
predicate text ("Person drives Car", "Car is driven by Person"), and a sentence is looked up among every reading of
every declared fact type. Under NORMA's condition that no two readings of the schema render alike, every reading
parses back to its own fact type, any two readings of one fact type are equivalent under the kernel equivalence, nf
sends each to the fact type's primary reading, and a reading's nouns are its fact type's players in the places its
order gives, so whichever reading said it, a sentence fills the fact type's roles.

Part C gives the reader's segmentation with those properties proved, the precursor's (GraphDL's toPredicate over
nounListToRegex): the vocabulary's declared noun names matched longest first on word boundaries, the rest predicate
text. Its condition is local and checkable: at each role the longest declared noun matching there is that role's noun,
and inside predicate text no declared noun matches.

Not covered, and so still the paper's claim alone: the lexer itself (that the lexical condition makes keyword phrases
tokens); a hyphen-bound adjective on a reading's first role, or on a role that a subset or a clause names; a quantifier
over a role whose bare adjective and noun read as a declared noun ("Status has Display- Name" where Display Name is
declared), or whose adjective holds a second hyphen; clauses whose subject is not their first role ("some X meters as
that X"); a For-each sentence's subscripts and values; a rule's numbered variables ("Commit1"); a rule said antecedents
first one of whose readings says the word "then"; a comparison with a literal, which Core.LiteralComparison reads. A
sentence whose compiled object drops a clause (a
prohibition whose last clause compares two values, which compiles to a population restriction holding nothing of the
comparison) is outside every family here: its round trip fails in the compile, not the verbalizer, and Part A says that
is where it must be settled.
-/
namespace Verbalization

/-! ## Part A: what Proposition 1 needs of the round trip -/

section Canonical
variable {Sent Syn Obj : Type} (parse : Sent → Option Syn) (compile : Syn → Obj) (verbalize : Obj → Sent)

/-- nf = verbalize ∘ compile ∘ parse, defined where parse is. -/
def nf (r : Sent) : Option Sent := (parse r).map fun s => verbalize (compile s)

/-- The kernel equivalence of compile ∘ parse: two sentences are equivalent when they compile to one object. -/
def Equiv (r r' : Sent) : Prop := (parse r).map compile = (parse r').map compile

/-- The round trip over what parsing yields: what a parsed sentence compiles to, verbalized and parsed again,
compiles to it again. -/
def RoundTrip : Prop :=
  ∀ r s, parse r = some s → (parse (verbalize (compile s))).map compile = some (compile s)

variable {parse compile verbalize}

/-- nf(r) ∼ r. -/
theorem nf_equiv (rt : RoundTrip parse compile verbalize) {r r' : Sent}
    (h : nf parse compile verbalize r = some r') : Equiv parse compile r' r := by
  unfold nf at h
  cases hp : parse r with
  | none => simp [hp] at h
  | some s =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    unfold Equiv
    rw [rt r s hp, hp]
    rfl

/-- nf ∘ nf = nf. -/
theorem nf_idem (rt : RoundTrip parse compile verbalize) {r r' : Sent}
    (h : nf parse compile verbalize r = some r') : nf parse compile verbalize r' = some r' := by
  unfold nf at h ⊢
  cases hp : parse r with
  | none => simp [hp] at h
  | some s =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    have hr := rt r s hp
    cases hq : parse (verbalize (compile s)) with
    | none => simp [hq] at hr
    | some s' =>
      simp only [hq, Option.map_some, Option.some.injEq] at hr
      simp [hr]

end Canonical

/-! ## Part B: the admitted families, and their round trip -/

/-- The quantifier before a binary reading's second role: uniqueness (at most one, exactly one), mandatory (at
least one, some) and frequency (at most n, at least n, at least n and at most m). -/
inductive Quant where
  | atMostOne
  | exactlyOne
  | atLeastOne
  | some
  | atMost (n : Nat)
  | atLeast (n : Nat)
  | between (n m : Nat)
deriving DecidableEq, Repr

/-- The ring adjectives, said after a reading: "… is irreflexive". -/
inductive Ring where
  | irreflexive
  | asymmetric
  | antisymmetric
  | symmetric
  | intransitive
  | transitive
  | acyclic
  | reflexive
deriving DecidableEq, Repr

/-- How many of a list of clauses hold: exclusion, exclusive-or, inclusive-or. -/
inductive Holds where
  | atMostOne
  | exactlyOne
  | atLeastOne
deriving DecidableEq, Repr

inductive Deon where
  | obligatory
  | forbidden
deriving DecidableEq, Repr

/-- An aggregate's fold: the number of the values it folds, their sum, their average, or the greatest or the least of
them. -/
inductive Fold where
  | count
  | sum
  | avg
  | max
  | min
deriving DecidableEq, Repr

/-- The formal items: each keyword phrase is one token, as the reader's lexer makes it. -/
inductive Kw where
  | each
  | quant (q : Quant)
  | isAnEntityType
  | isAValueType
  | isASubtypeOf
  | derived
  /-- "/" between a fact type's readings -/
  | slash
  /-- "is irreflexive" and the rest -/
  | ring (k : Ring)
  /-- "The possible values of", then "are" -/
  | possibleValuesOf
  | are
  /-- "For each", then the noun, a comma and "at most one of the following holds:" and the rest, each clause opening
  "that" -/
  | forEach
  | holds (h : Holds)
  | that
  | semi
  /-- "If some", "some", "then that" -/
  | ifSome
  | someKw
  | thenThat
  /-- "If" opening a sentence but "If some": a ring constraint's long form, its antecedents first -/
  | ifOpen
  /-- "if", "and", "it is not true that": a rule's connective, its antecedents' joiner, a denied antecedent -/
  | ifKw
  | andKw
  | notTrue
  | iff
  /-- "is the count of", "is the sum of", "is the max of", "is the min of": an aggregate's fold, after the name of the value it gives -/
  | aggOf (f : Fold)
  /-- "or" between a disjunctive mandatory's clauses -/
  | orKw
  | comma
  /-- "combination occurs at most once in the population of" -/
  | combination
  /-- "In each population of", opening NORMA's wording of a uniqueness over a combination of roles, and "combination
  occurs at most once", ending it -/
  | inEachPopulationOf
  | combinationOnce
  | lbrace
  | rbrace
  | mutuallyExclusiveSubtypesOf
  /-- "It is obligatory that", "It is forbidden that" -/
  | deon (d : Deon)
  /-- "It is impossible that": Halpin and Curland's negative verbalization -/
  | impossible
  /-- "It is possible that": Halpin and Curland's verbalization of a role no uniqueness constrains -/
  | possible
  /-- "more than one", "the same": a role's binder in a possibility or a negative verbalization -/
  | moreThanOne
  | theSame
  /-- "for some", opening a possibility's clause before the noun it binds, which the clause's fact says "that" -/
  | forSome
  /-- "No", opening a sentence: a ring said of its noun ("No A p itself"); and "no" opening a rule's antecedent, before
  its first noun (Q.no) -/
  | no
  /-- "may cycle back to itself via one or more traversals through", after an acyclic ring's noun -/
  | cyclesBack
  /-- "The data type of", then the value type, "is" and its data type -/
  | dataTypeOf
  /-- "objectifies" and the opening double quote of the reading after it, and the closing quote: N objectifies "R" -/
  | objectifies
  | endQuote
deriving DecidableEq, Repr

inductive Tok where
  | kw (k : Kw)
  | word (w : String)
  | ref (mode : String)
  /-- a quoted literal: 'error' -/
  | lit (v : String)
  /-- a subscript after a noun: the 1 of Room1 -/
  | sub (n : Nat)
deriving DecidableEq, Repr

abbrev Words := List String

/-- An elementary fact-type reading: a noun, then each further role as its predicate text and its noun, then the
predicate text after the last role (empty for most binaries, the whole predicate of a unary). -/
structure Reading where
  head : Words
  mids : List (Words × Words)
  tail : Words
deriving DecidableEq, Repr

def Reading.words (r : Reading) : Words := r.head ++ (r.mids.flatMap fun m => m.1 ++ m.2) ++ r.tail

/-! ### Hyphen binding

NORMA's hyphen binds an adjective to the noun after it: "Value Range has lower- Bound" plays Bound in a role whose
name is lower Bound, and "Person has first- given Name" binds "first given". The lexer splits the hyphen off its word,
so a bound adjective is its words with "-" after the first of them. A reading's roles after its first noun may each
carry one. -/

/-- A reading whose roles after the first may bind an adjective: each is its predicate text, its adjective (none
when empty) and its noun. -/
structure BReading where
  head : Words
  mids : List (Words × Words × Words)
  tail : Words
deriving DecidableEq, Repr

/-- An adjective as it is said: "-" after its first word. -/
def hyph : Words → Words
  | [] => []
  | w :: ws => w :: "-" :: ws

/-- An adjective bare, said with its hyphen or without: the "-" after its first word dropped. -/
def unhyph : Words → Words
  | w :: y :: ws => if y = "-" then w :: ws else w :: y :: ws
  | ws => ws

theorem unhyph_bare : ∀ adj : Words, (!adj.contains "-") = true → unhyph adj = adj
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: _, h => by
    have hy : y ≠ "-" := by rintro rfl; simp at h
    simp [unhyph, hy]

/-- The reading as words split by nouns, an adjective said as part of the text before its noun. -/
def BReading.unbind (r : BReading) : Reading :=
  ⟨r.head, r.mids.map (fun m => (m.1 ++ hyph m.2.1, m.2.2)), r.tail⟩

def BReading.words (r : BReading) : Words := r.unbind.words

/-- The text before a bound adjective, and the adjective: everything from the word the first "-" follows. -/
def splitHyph : Words → Words × Words
  | [] => ([], [])
  | [w] => ([w], [])
  | w :: y :: rest => if y = "-" then ([], w :: rest) else let p := splitHyph (y :: rest); (w :: p.1, p.2)

def bind (r : Reading) : BReading :=
  ⟨r.head, r.mids.map (fun m => ((splitHyph m.1).1, (splitHyph m.1).2, m.2)), r.tail⟩

/-- An adjective's first word is not "-". -/
def adjOK : Words → Bool
  | [] => true
  | w :: _ => w != "-"

/-- A role's text holds no "-", and its adjective's first word is not "-". -/
def hyphOK (m : Words × Words × Words) : Bool := !(m.1.contains "-") && adjOK m.2.1

def wfHyph (r : BReading) : Bool := r.mids.all hyphOK

/-- A reading with no adjective. -/
def BReading.plain (r : Reading) : BReading := ⟨r.head, r.mids.map (fun m => (m.1, [], m.2)), r.tail⟩

/-- How a role of a rule's reading is said before its noun: bare, "some" (a new variable), "that" (an earlier one). -/
inductive Q where
  | bare
  | some
  | that
  /-- a quantifier before a role's noun: the role a For-each sentence does not span -/
  | quant (q : Quant)
  /-- "more than one" before a role's noun: a role played more than once -/
  | moreThanOne
  /-- "the same" before a role's noun: one instance at that role of each fact said -/
  | theSame
  /-- "no" before the first noun of a rule's antecedent: a variable of its own, and the antecedent denied of each of
  its values (`no Status is initial in that State Machine Definition`) -/
  | no
deriving DecidableEq, Repr

/-- A role's term in a rule: its binder, the subscript after its noun, and the value it is held to. -/
structure Term where
  q : Q := .bare
  sub : Option Nat := none
  val : Option String := none
deriving DecidableEq, Repr

/-- A reading of a rule with a term for each role. -/
structure Atom where
  r : BReading
  ts : List Term
deriving DecidableEq, Repr

/-! ### The objects and their primary readings -/

inductive Obj where
  /-- N(.mode) is an entity type; the empty mode where none is said, as of a subtype, identified as its supertype is -/
  | entityType (n : Words) (refMode : String)
  | valueType (n : Words)
  | subtype (sub sup : Words)
  /-- {A, B} are mutually exclusive subtypes of C -/
  | exclusiveSubtypes (subs : List Words) (sup : Words)
  /-- The possible values of N are 'v1', 'v2' -/
  | values (n : Words) (vs : List String)
  /-- A fact about instances: the reading with each role's value quoted after its noun, 'v1' and so on -/
  | fact (r : BReading) (vals : List String)
  | factType (r : BReading) (derived : Bool)
  /-- A fact type said in its primary reading and its alternates, "/" between them, each alternate saying the same
  roles in its own order. -/
  | readings (r : BReading) (alts : List BReading) (derived : Bool)
  /-- Each a pred q adj b tail: the quantifier q before the second role of the binary reading a pred b tail, whose
  role binds the adjective adj (none when empty), said bare before its noun. -/
  | quantified (q : Quant) (a pred adj b tail : Words)
  /-- Each N1, N2 combination occurs at most once in the population of the reading -/
  | combination (ns : List Words) (r : BReading)
  /-- the reading is irreflexive, and the rest -/
  | ring (k : Ring) (r : BReading)
  /-- For each X, h of the following holds: that X c1; that X c2 (Halpin and Curland's group exclusion and
  exclusive-or, the noun said as their compact For-each quantifier says it, `for each {0}, {1}`) -/
  | choice (h : Holds) (x : Words) (clauses : List Words)
  /-- For each X1, …, X(n-1) and Xn, an atom: Halpin and Curland's uniqueness, or mandatory, said of the roles the
  nouns play, each such role said "that" before its noun, and its other role said with a quantifier, or "some" -/
  | forEach (xs : List Words) (x : Words) (a : Atom)
  /-- Each X c1 or c2 or …: Halpin and Curland's disjunctive mandatory, an inclusive-or over roles X plays, each
  clause a reading of X's role said first and X said once, before the first (each); or For each X, a1 or a2 or …,
  each atom saying X's role "that" (not each); each clause says each other role "some". With one clause, said after
  "Each", it is their simple mandatory on a role of a reading of any arity (`Each A r1 some B r2 some C`) -/
  | disj (each : Bool) (x : Words) (as : List Atom)
  /-- A rule: its consequent reading if (or if and only if) its antecedents, each said or denied. A subset or
  equality constraint and a derivation rule are this one sentence: whether it fills (its consequent fact type
  derived) or rejects (asserted) is the fact type's to say, not the sentence's. -/
  | rule (iff : Bool) (cons : BReading) (antes : List (Bool × BReading))
  /-- It is obligatory that, or forbidden that, a constraint -/
  | deontic (d : Deon) (o : Obj)
  /-- A rule whose roles are bound: its consequent if (or iff) its antecedents, each said or denied, each role said
  bare, "some" or "that" before its noun, with a subscript or a value after it -/
  | drule (iff : Bool) (cons : Atom) (antes : List (Bool × Atom))
  /-- A join subset: its consequent's atoms, "and" between each two, if its antecedents, each said or denied, or, if
  and only if them, a join equality. Each role is said bare, "some" or "that" before its noun, with a subscript or a
  value after it, so a noun the consequent and an antecedent both say joins them: Halpin's subset and equality
  constraints between the projections of two join paths, and, where an atom of its consequent compares two values,
  NORMA's value comparison over the path its other atoms join -/
  | jrule (iff : Bool) (cons : List Atom) (antes : List (Bool × Atom))
  /-- An aggregate: its consequent if (or iff) V is the count, or the sum, of X where its antecedents, each said or
  denied, V naming a role of the consequent and X a role of an antecedent, each by the words its noun is said in and its
  subscript -/
  | agg (iff : Bool) (cons : Atom) (v : Words × Option Nat) (f : Fold) (x : Words × Option Nat)
      (antes : List (Bool × Atom))
  /-- It is impossible that (or, deontic, it is forbidden that) a1 and a2 and …: no binding of the atoms' roles makes
  each of them a fact. Halpin and Curland's negative verbalization of a join, and the prohibition of a fact or of facts
  together, each role said bare, "some" or "that" before its noun, with a subscript or a value after it -/
  | impossible (deontic : Bool) (as : List Atom)
  /-- For each X, or For each X and Y, h of the following holds: a1; a2; …: Halpin and Curland's exclusion and
  exclusive-or over roles of fact types, each clause a fact in its own reading, the For-each nouns said "that" and each
  other role "some" -/
  | choiceOf (h : Holds) (xs : List Words) (x : Words) (as : List Atom)
  /-- The data type of N is t: the data type of a value type's values -/
  | dataType (n : Words) (t : String)
  /-- It is possible that c1 and that c2 …: Halpin and Curland's verbalization of a role no uniqueness constrains,
  each clause a fact with a role said "more than one" ("It is possible that some Person reviews more than one Paper and
  that more than one Person reviews the same Paper"), or "for some" a noun, then that fact saying "that" before it, as
  NORMA says a ring fact type's ("It is possible that for some Person1, more than one Person2 is a parent of that
  Person1") -/
  | possible (cs : List (Option (Words × Option Nat) × Atom))
  /-- N objectifies "R": Halpin's objectification, the fact type the reading R is declared in made an object type N,
  whose instances are its facts -/
  | objectifies (n : Words) (r : BReading)
deriving DecidableEq, Repr

def ws (w : Words) : List Tok := w.map Tok.word

/-- Chunks said with a separator between each two. -/
def sepBy (sep : Tok) : List (List Tok) → List Tok
  | [] => []
  | x :: xs => x ++ xs.flatMap (sep :: ·)

/-- A list of values as it is said: the literals, a comma between each two. -/
def litList (vs : List String) : List Tok := sepBy (.kw .comma) (vs.map fun v => [.lit v])

def clause (x c : Words) : List Tok := .kw .that :: ws (x ++ c)

/-- An antecedent as it is said: denied with "it is not true that", else as it reads. -/
def ante (a : Bool × BReading) : List Tok := (if a.1 then [.kw .notTrue] else []) ++ ws a.2.words

/-- A fact's tokens: the reading's words with each role's value quoted after its noun. -/
def factToks (r : BReading) (vals : List String) : List Tok :=
  ws r.unbind.head ++ (.lit (vals.headD "") ::
    (((r.unbind.mids.zip vals.tail).flatMap fun p => ws (p.1.1 ++ p.1.2) ++ [.lit p.2]) ++ ws r.unbind.tail))

def qToks : Q → List Tok
  | .bare => []
  | .some => [.kw .someKw]
  | .that => [.kw .that]
  | .quant q => [.kw (.quant q)]
  | .moreThanOne => [.kw .moreThanOne]
  | .theSame => [.kw .theSame]
  | .no => [.kw .no]

/-- What follows a role's noun: its subscript, then its value. -/
def afterToks (t : Term) : List Tok :=
  (match t.sub with | some n => [.sub n] | none => []) ++ (match t.val with | some v => [.lit v] | none => [])

/-- A further role: its text, its binder, its adjective and noun, then its subscript and value. -/
def midToks (m : Words × Words × Words) (t : Term) : List Tok :=
  ws m.1 ++ (qToks t.q ++ (ws (hyph m.2.1 ++ m.2.2) ++ afterToks t))

def atomToks (a : Atom) : List Tok :=
  qToks (a.ts.headD {}).q ++ (ws a.r.head ++ (afterToks (a.ts.headD {}) ++
    (((a.r.mids.zip a.ts.tail).flatMap fun p => midToks p.1 p.2) ++ ws a.r.tail)))

/-- An atom's tokens after its first role's noun: its further roles, then its tail. A disjunctive mandatory says each
clause so, its noun said once, before the first. -/
def restToks (a : Atom) : List Tok := ((a.r.mids.zip a.ts.tail).flatMap fun p => midToks p.1 p.2) ++ ws a.r.tail

/-- Whether an atom says its first role "no", which denies the antecedent it says. -/
def noFirst (a : Atom) : Bool := (a.ts.headD {}).q == .no

/-- An antecedent of a bound rule: denied with "it is not true that", or by the "no" before its first noun (noFirst),
else as it reads. -/
def danteToks (a : Bool × Atom) : List Tok := (if a.1 && !noFirst a.2 then [.kw .notTrue] else []) ++ atomToks a.2

/-- A role an aggregate names: the words its noun is said in, then its subscript. -/
def nameToks (n : Words × Option Nat) : List Tok := ws n.1 ++ (match n.2 with | some k => [.sub k] | none => [])

/-- An aggregate's fold as it is said: the name of the value it gives, the fold, and the name of the role it folds. -/
def aggToks (v : Words × Option Nat) (f : Fold) (x : Words × Option Nat) : List Tok :=
  nameToks v ++ .kw (.aggOf f) :: nameToks x

/-- A For-each sentence's nouns, the chunks between its commas: the last two said with "and" between them. -/
def andWords : List Words → Words → List Words
  | [], x => [x]
  | [y], x => [y ++ "and" :: x]
  | y :: z :: rest, x => y :: andWords (z :: rest) x

/-- An entity type's reference mode as it is said: none where it has none. -/
def refToks (m : String) : List Tok := if m = "" then [] else [.ref m]

/-- A possibility's clause: its fact as it reads, after "for some" and the noun it binds, with its subscript, where
one is said. -/
def clauseToks : Option (Words × Option Nat) × Atom → List Tok
  | (none, a) => atomToks a
  | (some b, a) => .kw .forSome :: (nameToks b ++ .kw .comma :: atomToks a)

/-- A possibility's clauses: the first as it reads, each further one after "that". -/
def possClauses : List (Option (Words × Option Nat) × Atom) → List (List Tok)
  | [] => []
  | c :: cs => clauseToks c :: cs.map fun c => .kw .that :: clauseToks c

/-- The primary reading of each object. -/
def verbalize : Obj → List Tok
  | .entityType n m => ws n ++ (refToks m ++ [.kw .isAnEntityType])
  | .valueType n => ws n ++ [.kw .isAValueType]
  | .subtype a b => ws a ++ .kw .isASubtypeOf :: ws b
  | .exclusiveSubtypes subs sup =>
    .kw .lbrace :: (sepBy (.kw .comma) (subs.map ws) ++ .kw .rbrace :: .kw .mutuallyExclusiveSubtypesOf :: ws sup)
  | .values n vs => .kw .possibleValuesOf :: (ws n ++ .kw .are :: litList vs)
  | .fact r vs => factToks r vs
  | .factType r d => ws r.words ++ (if d then [.kw .derived] else [])
  | .readings r as d => sepBy (.kw .slash) ((r :: as).map fun x => ws x.words) ++ (if d then [.kw .derived] else [])
  | .quantified q a p adj b t => .kw .each :: (ws (a ++ p) ++ .kw (.quant q) :: ws (adj ++ b ++ t))
  | .combination ns r => .kw .each :: (sepBy (.kw .comma) (ns.map ws) ++ .kw .combination :: ws r.words)
  | .ring k r => ws r.words ++ [.kw (.ring k)]
  | .choice h x cs => .kw .forEach :: (ws x ++ .kw .comma :: .kw (.holds h) :: sepBy (.kw .semi) (cs.map (clause x)))
  | .forEach xs x a => .kw .forEach :: sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a])
  | .disj true x as => .kw .each :: (ws x ++ sepBy (.kw .orKw) (as.map restToks))
  | .disj false x as => .kw .forEach :: (ws x ++ .kw .comma :: sepBy (.kw .orKw) (as.map atomToks))
  | .rule i c as => ws c.words ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) (as.map ante)
  | .deontic d o => .kw (.deon d) :: verbalize o
  | .drule i c as => atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) (as.map danteToks)
  | .jrule i cs as =>
    sepBy (.kw .andKw) (cs.map atomToks) ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) (as.map danteToks)
  | .agg i c v f x as =>
    atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) (aggToks v f x :: as.map danteToks)
  | .impossible d as => .kw (if d then .deon .forbidden else .impossible) :: sepBy (.word "and") (as.map atomToks)
  | .choiceOf h xs x as => .kw .forEach :: (sepBy (.kw .comma) ((andWords xs x).map ws) ++
      .kw .comma :: .kw (.holds h) :: sepBy (.kw .semi) (as.map atomToks))
  | .dataType n t => .kw .dataTypeOf :: (ws n ++ [.word "is", .word t])
  | .possible cs => .kw .possible :: sepBy (.word "and") (possClauses cs)
  | .objectifies n r => ws n ++ .kw .objectifies :: (ws r.words ++ [.kw .endQuote])

/-! ### The pieces every segmentation shares -/

/-- The longest prefix whose elements satisfy p, and what follows it. -/
def span (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => if p x then let r := span p xs; (x :: r.1, r.2) else ([], x :: xs)

/-- The tokens before the first keyword, and that keyword and what follows it. -/
def breakKw : List Tok → List Tok × Option (Kw × List Tok)
  | [] => ([], none)
  | .kw k :: rest => ([], some (k, rest))
  | t :: rest => let r := breakKw rest; (t :: r.1, r.2)

/-- The tokens before the first occurrence of one keyword, and what follows it. -/
def breakAt (k : Kw) : List Tok → Option (List Tok × List Tok)
  | [] => none
  | t :: rest => if t = .kw k then some ([], rest) else (breakAt k rest).map fun p => (t :: p.1, p.2)

/-- A list of tokens cut at each separator: its first chunk and the rest. -/
def splitTok (sep : Tok) : List Tok → List Tok × List (List Tok)
  | [] => ([], [])
  | t :: rest => let r := splitTok sep rest; if t = sep then ([], r.1 :: r.2) else (t :: r.1, r.2)

/-- The words of tokens that are all words. -/
def words? : List Tok → Option Words
  | [] => some []
  | .word w :: rest => (words? rest).map (w :: ·)
  | _ => none

/-- The values of tokens that are all literals. -/
def lits? : List Tok → Option (List String)
  | [] => some []
  | .lit v :: rest => (lits? rest).map (v :: ·)
  | _ => none

/-- The values of a list of literals said one after another, a comma between each two: none where it is empty. -/
def litsC? : List Tok → Option (List String)
  | [.lit v] => some [v]
  | .lit v :: .kw .comma :: rest => (litsC? rest).map (v :: ·)
  | _ => none

/-- The noun of an entity type and its reference mode: words, then the mode, the empty mode where none is said. -/
def entityPre : List Tok → Option (Words × String)
  | [] => some ([], "")
  | [.ref m] => some ([], m)
  | .word w :: rest => (entityPre rest).map fun p => (w :: p.1, p.2)
  | _ => none

/-- What follows a prefix. -/
def stripPrefix : Words → Words → Option Words
  | [], w => some w
  | a :: as, b :: bs => if a = b then stripPrefix as bs else none
  | _ :: _, [] => none

/-- Each chunk's words, where all are. -/
def allWords : List (List Tok) → Option (List Words)
  | [] => some []
  | c :: cs => do let w ← words? c; let r ← allWords cs; pure (w :: r)

/-- Each clause "that x c", its c. -/
def clauses (x : Words) : List (List Tok) → Option (List Words)
  | [] => some []
  | c :: cs => do
    let w ← (match c with | .kw .that :: rest => words? rest | _ => none)
    let c' ← stripPrefix x w
    let r ← clauses x cs
    pure (c' :: r)

/-- The words that follow a reading's first noun: each further role's text and noun, then the tail. -/
def restOf (ms : List (Words × Words)) (tl : Words) : Words := (ms.flatMap fun m => m.1 ++ m.2) ++ tl

theorem words_eq (r : Reading) : r.words = r.head ++ restOf r.mids r.tail := by
  simp [Reading.words, restOf, List.append_assoc]

theorem breakKw_ws (w : Words) (rest : List Tok) (k : Kw) :
    breakKw (ws w ++ .kw k :: rest) = (ws w, some (k, rest)) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem breakKw_ws_nil (w : Words) : breakKw (ws w) = (ws w, none) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem breakKw_ws_ref (w : Words) (m : String) (k : Kw) :
    breakKw (ws w ++ [.ref m, .kw k]) = (ws w ++ [.ref m], some (k, [])) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem words_ws (w : Words) : words? (ws w) = some w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, words?] at ih ⊢; simp [ih]

theorem litsC_litList {vs : List String} (h : vs ≠ []) : litsC? (litList vs) = some vs := by
  induction vs with
  | nil => exact absurd rfl h
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws' =>
      have e : litList (v :: w :: ws') = .lit v :: .kw .comma :: litList (w :: ws') := by
        simp [litList, sepBy]
      rw [e, litsC?, ih (List.cons_ne_nil _ _)]
      rfl

theorem entityPre_ws (w : Words) (m : String) : entityPre (ws w ++ [.ref m]) = some (w, m) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, entityPre] at ih ⊢; simp [ih]

theorem entityPre_ws_nil (w : Words) : entityPre (ws w) = some (w, "") := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, entityPre] at ih ⊢; simp [ih]

theorem stripPrefix_append (x c : Words) : stripPrefix x (x ++ c) = some c := by
  induction x with
  | nil => rfl
  | cons a as ih => simp [stripPrefix, ih]

theorem breakAt_append (k : Kw) (x rest : List Tok) (hx : .kw k ∉ x) :
    breakAt k (x ++ .kw k :: rest) = some (x, rest) := by
  induction x with
  | nil => simp [breakAt]
  | cons t ts ih =>
    have ht : t ≠ .kw k := fun e => hx (by simp [e])
    have hts : .kw k ∉ ts := fun h => hx (by simp [h])
    simp [breakAt, ht, ih hts]

theorem splitTok_append (sep : Tok) (x rest : List Tok) (hx : sep ∉ x) :
    splitTok sep (x ++ rest) = (x ++ (splitTok sep rest).1, (splitTok sep rest).2) := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
    have ht : t ≠ sep := fun e => hx (by simp [e])
    have hts : sep ∉ ts := fun h => hx (by simp [h])
    simp [splitTok, ht, ih hts]

theorem splitTok_sepBy (sep : Tok) (x : List Tok) (xs : List (List Tok)) (h : ∀ y ∈ x :: xs, sep ∉ y) :
    splitTok sep (sepBy sep (x :: xs)) = (x, xs) := by
  induction xs generalizing x with
  | nil =>
    have := splitTok_append sep x [] (h x (by simp))
    simpa [sepBy, splitTok] using this
  | cons y ys ih =>
    have hy : ∀ z ∈ y :: ys, sep ∉ z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have e : sepBy sep (x :: y :: ys) = x ++ sep :: sepBy sep (y :: ys) := by simp [sepBy]
    rw [e, splitTok_append sep x _ (h x (by simp))]
    have hs : splitTok sep (sep :: sepBy sep (y :: ys)) = ([], y :: ys) := by
      simp only [splitTok, ih y hy, ite_true]
    rw [hs]
    simp

theorem allWords_map (l : List Words) : allWords (l.map ws) = some l := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [allWords, words_ws, ih]

theorem clauses_map (x : Words) (cs : List Words) : clauses x (cs.map (clause x)) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [clauses, clause, words_ws, stripPrefix_append, ih]

theorem ws_no_kw (w : Words) (k : Kw) : .kw k ∉ ws w := by simp [ws]

theorem pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem drop_append_length (a p : List α) : (a ++ p).drop a.length = p := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ### Hyphen binding comes back -/

theorem splitHyph_bound (t adj : Words) (ht : "-" ∉ t) (ha : adjOK adj = true) :
    splitHyph (t ++ hyph adj) = (t, adj) := by
  induction t with
  | nil =>
    cases adj with
    | nil => rfl
    | cons w ws => simp [hyph, splitHyph]
  | cons x t ih =>
    have hx : x ≠ "-" := fun e => ht (by simp [e])
    have ht' : "-" ∉ t := fun h => ht (by simp [h])
    have ih' := ih ht'
    cases ht2 : t ++ hyph adj with
    | nil =>
      have e1 : t = [] := (List.append_eq_nil_iff.mp ht2).1
      have e2 : hyph adj = [] := (List.append_eq_nil_iff.mp ht2).2
      subst e1
      have : adj = [] := by cases adj with | nil => rfl | cons _ _ => simp [hyph] at e2
      subst this
      simp [hyph, splitHyph]
    | cons y rest =>
      have hy : y ≠ "-" := by
        cases t with
        | cons t0 t' =>
          simp only [List.cons_append, List.cons.injEq] at ht2
          rw [← ht2.1]; exact fun e => ht' (by simp [e])
        | nil =>
          cases adj with
          | nil => simp [hyph] at ht2
          | cons w ws =>
            simp only [hyph, List.nil_append, List.cons.injEq] at ht2
            rw [← ht2.1]; simpa [adjOK] using ha
      rw [ht2] at ih'
      show splitHyph (x :: (t ++ hyph adj)) = _
      rw [ht2]
      simp [splitHyph, hy, ih']

theorem bind_unbind (r : BReading) (h : wfHyph r = true) : bind r.unbind = r := by
  obtain ⟨hd, ms, tl⟩ := r
  simp only [bind, BReading.unbind, BReading.mk.injEq, true_and, and_true, List.map_map]
  simp only [wfHyph, List.all_eq_true] at h
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (by simp)
    have hms : ∀ x ∈ ms, hyphOK x = true := fun x hx => h x (by simp [hx])
    obtain ⟨t, adj, n⟩ := m
    simp only [hyphOK, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have ht : "-" ∉ t := fun hin => by
      have h1 := List.contains_iff_mem.mpr hin
      rw [hm.1] at h1
      exact Bool.false_ne_true h1
    simp only [List.map_cons, Function.comp]
    rw [splitHyph_bound t adj ht hm.2, ih hms]

/-! ### The families, over any segmentation of a reading

A segmentation says how a reading's words come apart into its nouns and its predicate text. The families need three
properties of it: a well-formed reading's words split back into that reading, a noun followed by text splits back into
that noun and that text, and text, if any, followed by words that open with a noun splits back into that text and those
words. -/

structure Segmenter where
  /-- The noun a word list opens with, and what follows it. -/
  nounSplit : Words → Words × Words
  /-- The predicate text a word list opens with, before its first noun, and what follows it. -/
  textSplit : Words → Words × Words
  /-- The reading of a word list. -/
  readingOf : Words → Option Reading
  nounOK : Words → Bool
  pairOK : Words → Words → Bool
  textOK : Words → Words → Bool
  readingOK : Reading → Bool
  pair_split : ∀ a p, pairOK a p = true → nounSplit (a ++ p) = (a, p)
  text_split : ∀ t r, textOK t r = true → textSplit (t ++ r) = (t, r)
  pair_text : ∀ a p, pairOK a p = true → textSplit (a ++ p) = ([], a ++ p)
  reading_split : ∀ r, readingOK r = true → readingOf r.words = some r

section Families
variable (S : Segmenter)

/-- A reading with its bound adjectives. -/
def readingB (w : Words) : Option BReading := (S.readingOf w).map bind

def wfB (r : BReading) : Bool := S.readingOK r.unbind && wfHyph r

theorem readingB_words (r : BReading) (h : wfB S r = true) : readingB S r.words = some r := by
  simp only [wfB, Bool.and_eq_true] at h
  simp [readingB, BReading.words, S.reading_split _ h.1, bind_unbind r h.2]

/-- After "Each": a quantified binary reading, its second role's adjective read bare whether said with its hyphen
or without, or a combination's uniqueness. -/
def parseEach (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.quant q, post)) => do
    let w1 ← words? pre
    let w2 ← words? post
    let (a, p) := S.nounSplit w1
    let (adj, w3) := S.textSplit w2
    let (b, t) := S.nounSplit w3
    pure (.quantified q a p (unhyph adj) b t)
  | _ => do
    let (names, post) ← breakAt .combination rest
    let (n0, ns) := splitTok (.kw .comma) names
    let ns ← allWords (n0 :: ns)
    let w ← words? post
    let r ← readingB S w
    pure (.combination ns r)

def parseExclusive (rest : List Tok) : Option Obj := do
  let (names, post) ← breakAt .rbrace rest
  let (n0, ns) := splitTok (.kw .comma) names
  let subs ← allWords (n0 :: ns)
  match post with
  | .kw .mutuallyExclusiveSubtypesOf :: sup => do
    let sup ← words? sup
    pure (.exclusiveSubtypes subs sup)
  | _ => none

def parseValues (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.are, post)) => do
    let n ← words? pre
    let vs ← litsC? post
    pure (.values n vs)
  | _ => none

def parseChoice (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.comma, .kw (.holds h) :: post)) => do
    let x ← words? pre
    let (c0, cs) := splitTok (.kw .semi) post
    let cs ← clauses x (c0 :: cs)
    pure (.choice h x cs)
  | _ => none

def parseSubset (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.someKw, r1)) =>
    match breakKw r1 with
    | (bt, some (.thenThat, r2)) =>
      match breakKw r2 with
      | (pre2, some (.that, r3)) => do
        let w1 ← words? pre
        let b ← words? bt
        let w2 ← words? pre2
        let b' ← words? r3
        let (a, p) := S.nounSplit w1
        let (a', q) := S.nounSplit w2
        if a' = a ∧ b' = b then pure (.rule false ⟨a, [(q, [], b)], []⟩ [(false, ⟨a, [(p, [], b)], []⟩)])
        else none
      | _ => none
    | _ => none
  | _ => none

/-- One antecedent: denied when it opens with "it is not true that". -/
def anteOf (c : List Tok) : Option (Bool × BReading) :=
  match c with
  | .kw .notTrue :: rest => ((words? rest).bind (readingB S)).map (true, ·)
  | c => ((words? c).bind (readingB S)).map (false, ·)

def antes : List (List Tok) → Option (List (Bool × BReading))
  | [] => some []
  | c :: cs => do
    let a ← anteOf S c
    let r ← antes cs
    pure (a :: r)

/-- Tokens with each "and" read as a word, as a reading that says "and" as its text reads it. -/
def wordAnd (ts : List Tok) : List Tok := ts.map fun t => if t = .kw .andKw then .word "and" else t

theorem wordAnd_ws (w : Words) : wordAnd (ws w) = ws w := by
  simp [wordAnd, ws]

/-- A rule: its consequent before the connective, its antecedents after it, joined by "and". A rule that binds no
role has one consequent, so an "and" before its connective is a word of that reading (wordAnd): `Order is packed and
shipped if Order is sent`. -/
def parseRule (i : Bool) (pre post : List Tok) : Option Obj := do
  let c ← (words? (wordAnd pre)).bind (readingB S)
  let (a0, as) := splitTok (.kw .andKw) post
  let as ← antes S (a0 :: as)
  pure (.rule i c as)

/-- The words of a list of tokens, and its quoted values. -/
def wordsOf (ts : List Tok) : Words := ts.filterMap fun | .word w => some w | _ => none
def litsOf (ts : List Tok) : List String := ts.filterMap fun | .lit v => some v | _ => none

/-- A fact: the reading its words say, and its values, where those say exactly these tokens. -/
def parseFact (ts : List Tok) : Option Obj := do
  let r ← readingB S (wordsOf ts)
  let vs := litsOf ts
  if factToks r vs = ts then pure (.fact r vs) else none

def bindTok : Tok → Bool
  | .kw .someKw | .kw .that | .kw .no | .sub _ | .lit _ | .kw (.aggOf _) => true
  | _ => false

def connTok : Tok → Bool
  | .kw .iff | .kw .ifKw => true
  | _ => false

/-- Whether a sentence is a bound rule: a role bound by "some", "that", "no", a subscript, a value or an aggregate's
fold, and a connective. -/
def isDRule (ts : List Tok) : Bool := ts.any bindTok && ts.any connTok

/-- The tokens an atom is said in: words, a binder, a subscript, a value. -/
def atomTok : Tok → Bool
  | .word _ | .kw .someKw | .kw .that | .kw (.quant _) | .kw .moreThanOne | .kw .theSame | .kw .no | .sub _
  | .lit _ => true
  | _ => false

/-- The empty list, or one that opens with a word. -/
def wordy : List Tok → Prop
  | [] => True
  | .word _ :: _ => True
  | _ => False

def optQ : List Tok → Q × List Tok
  | .kw .someKw :: rest => (.some, rest)
  | .kw .that :: rest => (.that, rest)
  | .kw (.quant q) :: rest => (.quant q, rest)
  | .kw .moreThanOne :: rest => (.moreThanOne, rest)
  | .kw .theSame :: rest => (.theSame, rest)
  | .kw .no :: rest => (.no, rest)
  | ts => (.bare, ts)

/-- Exactly n words taken off the front. -/
def takeWords : Nat → List Tok → Option (List Tok)
  | 0, ts => some ts
  | n + 1, .word _ :: rest => takeWords n rest
  | _, _ => none

/-- A role's term: the binder already read, then its subscript and value if said. -/
def termAt (q : Q) (ts : List Tok) : Term × List Tok :=
  let (s, ts) := match ts with
    | .sub n :: rest => (some n, rest)
    | _ => (none, ts)
  let (v, ts) := match ts with
    | .lit v :: rest => (some v, rest)
    | _ => (none, ts)
  (⟨q, s, v⟩, ts)

/-- The further roles' terms, the reading's word counts telling where each noun is. -/
def midsOf : List (Words × Words × Words) → List Tok → Option (List Term × List Tok)
  | [], ts => some ([], ts)
  | m :: ms, ts => do
    let ts ← takeWords m.1.length ts
    let (q, ts) := optQ ts
    let ts ← takeWords (hyph m.2.1 ++ m.2.2).length ts
    let (t, ts) := termAt q ts
    let (rest, ts) ← midsOf ms ts
    pure (t :: rest, ts)

/-- A reading's terms in tokens that say it. -/
def termsOf (r : BReading) (ts : List Tok) : Option (List Term) := do
  let (q, ts) := optQ ts
  let ts ← takeWords r.head.length ts
  let (t0, ts) := termAt q ts
  let (rest, ts) ← midsOf r.mids ts
  let ts ← takeWords r.tail.length ts
  if ts.isEmpty then pure (t0 :: rest) else none

/-- An atom: the reading its words say, and its terms, where those say exactly these tokens. -/
def parseAtom (ts : List Tok) : Option Atom := do
  let r ← readingB S (wordsOf ts)
  let bs ← termsOf r ts
  if atomToks ⟨r, bs⟩ = ts then pure ⟨r, bs⟩ else none

/-- A bound rule's antecedent: denied where it opens with "it is not true that" and does not say its first role "no",
or where it opens with that "no"; else said. -/
def danteOf (c : List Tok) : Option (Bool × Atom) :=
  match c with
  | .kw .notTrue :: rest => (parseAtom S rest).bind fun a => if noFirst a then none else some (true, a)
  | .kw .no :: _ => (parseAtom S c).map (true, ·)
  | c => (parseAtom S c).map (false, ·)

/-- The tokens before a rule's connective, the connective, and what follows it. -/
def breakConn : List Tok → Option (Bool × List Tok × List Tok)
  | [] => none
  | t :: rest =>
    if t = .kw .iff then some (true, [], rest)
    else if t = .kw .ifKw then some (false, [], rest)
    else (breakConn rest).map fun p => (p.1, t :: p.2.1, p.2.2)

/-- A role an aggregate names: words, then a subscript where one is said. -/
def nameOf (ts : List Tok) : Option (Words × Option Nat) :=
  match ts.getLast? with
  | some (.sub k) => (words? ts.dropLast).map (·, some k)
  | _ => (words? ts).map (·, none)

/-- An aggregate's fold, where a rule's first antecedent says one: the name of the value it gives, the fold, and the
name of the role it folds. -/
def breakAgg (ts : List Tok) : Option ((Words × Option Nat) × Fold × (Words × Option Nat)) :=
  match breakKw ts with
  | (pre, some (.aggOf f, post)) => do
    let v ← nameOf pre
    let x ← nameOf post
    pure (v, f, x)
  | _ => none

/-- The atoms a rule's consequent says before its connective: the one its tokens say; else the atoms "and" puts apart,
a join subset's, where each is one; else the one the tokens say with each "and" read as a word of its reading, as
`Order is paid and shipped` says one where `shipped` alone is no atom. -/
def consAtoms (pre : List Tok) : Option (List Atom) :=
  match parseAtom S pre with
  | some c => some [c]
  | none =>
    let p := splitTok (.kw .andKw) pre
    match (p.1 :: p.2).mapM (parseAtom S) with
    | some cs => some cs
    | none => (parseAtom S (wordAnd pre)).map ([·])

/-- A bound rule, or an aggregate where the first chunk after the connective says a fold, where what precedes the
connective is one atom; else a join subset, what precedes it its consequent's atoms, "and" between each two
(consAtoms). In a rule "and" is the conjunction on either side of the connective, so a consequent that says it is
several atoms, and one only where a part "and" puts apart is no atom. -/
def parseDRule (ts : List Tok) : Option Obj := do
  let (i, pre, post) ← breakConn ts
  let (a0, as) := splitTok (.kw .andKw) post
  match consAtoms S pre with
  | some [c] =>
    match breakAgg a0 with
    | some (v, f, x) => do
      let as ← as.mapM (danteOf S)
      pure (.agg i c v f x as)
    | none => do
      let as ← (a0 :: as).mapM (danteOf S)
      pure (.drule i c as)
  | some cs => do
    let as ← (a0 :: as).mapM (danteOf S)
    pure (.jrule i cs as)
  | none => none

/-- The tokens of a rule said antecedents first, before its "then", and its consequent's: after "then that" the
consequent's first role is said "that", and after "then" alone the consequent is as it is said. -/
def breakThen : List Tok → Option (List Tok × List Tok)
  | [] => none
  | t :: rest =>
    if t = .kw .thenThat then some ([], .kw .that :: rest)
    else if t = .word "then" then some ([], rest)
    else (breakThen rest).map fun p => (t :: p.1, p.2)

/-- A rule said antecedents first, as Halpin verbalizes a subset constraint: "If some" and its antecedents, "and"
between each two, then its consequent, one atom, or a join subset's atoms, "and" between each two. The first
antecedent's first role is the one "If some" says "some". -/
def parseIfThen (rest : List Tok) : Option Obj := do
  let (ante, cons) ← breakThen rest
  let (a0, as) := splitTok (.kw .andKw) ante
  let as ← ((.kw .someKw :: a0) :: as).mapM (danteOf S)
  match parseAtom S cons with
  | some c => pure (.drule false c as)
  | none => do
    let (c0, cs) := splitTok (.kw .andKw) cons
    let cs ← (c0 :: cs).mapM (parseAtom S)
    pure (.jrule false cs as)

/-- A noun list's last chunk at its "and": the noun before it and the noun after. -/
def breakAnd : Words → Option (Words × Words)
  | [] => none
  | w :: rest => if w = "and" then some ([], rest) else (breakAnd rest).map fun p => (w :: p.1, p.2)

/-- A For-each sentence's nouns from the chunks between its commas: those before the last, and the last. -/
def andSplit : List Words → Option (List Words × Words)
  | [] => none
  | [l] => match breakAnd l with
    | some (b, a) => some ([b], a)
    | none => some ([], l)
  | y :: z :: rest => (andSplit (z :: rest)).map fun p => (y :: p.1, p.2)

/-- After "For each": the nouns, a comma between each two but the last two, "and" between those, then a comma and
the atom. -/
def parseForEach (rest : List Tok) : Option Obj := do
  let p := splitTok (.kw .comma) rest
  let body ← (p.1 :: p.2).getLast?
  let ns ← allWords (p.1 :: p.2).dropLast
  let (xs, x) ← andSplit ns
  let a ← parseAtom S body
  pure (.forEach xs x a)

/-- The noun and the subscript of the first role a rule says first among its antecedents. -/
def firstRole : Obj → Option (Words × Option Nat)
  | .drule _ _ ((_, a) :: _) | .jrule _ _ ((_, a) :: _) => some (a.r.head, (a.ts.headD {}).sub)
  | _ => none

/-- After "For each": a noun, a comma, then "if that" and that noun, and what "If some" says after its noun, as NORMA
verbalizes a constraint over the path its first noun opens (`For each A, if that A R some B and that A S some C then
that B is less than that C`). "For each A, if that A" and "If some A" say one thing, so it is the rule said antecedents
first. -/
def parseForEachIf (rest : List Tok) : Option Obj :=
  match breakAt .comma rest with
  | some (pre, .kw .ifKw :: .kw .that :: post) =>
    match nameOf pre, parseIfThen S post with
    | some n, some o => if firstRole o = some n then some o else none
    | _, _ => none
  | _ => none

/-- Whether an atom says no value and each role but the one at i with "some", as each clause of Halpin and Curland's
verbalization of a mandatory constraint does. -/
def someRest (i : Nat) (a : Atom) : Bool :=
  a.ts.zipIdx.all fun (t, j) => t.val.isNone && (j == i || t.q == .some || t.q == .quant .some)

/-- After "Each": a disjunctive mandatory's clauses, "or" between each two, the first an atom of the noun's role and
each after it that role's further roles and tail, the noun said once, each clause saying each other role "some"
(someRest). -/
def parseDisjEach (rest : List Tok) : Option Obj := do
  let p := splitTok (.kw .orKw) rest
  let a0 ← parseAtom S p.1
  let as ← p.2.mapM fun c => parseAtom S (ws a0.r.head ++ c)
  if (a0 :: as).all (someRest 0) then pure (.disj true a0.r.head (a0 :: as)) else none

/-- After "For each": the noun, a comma, then a disjunctive mandatory's atoms, "or" between each two. -/
def parseDisjFor (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.comma, post)) => do
    let x ← words? pre
    let p := splitTok (.kw .orKw) post
    let as ← (p.1 :: p.2).mapM (parseAtom S)
    pure (.disj false x as)
  | _ => none

/-- A fact type's readings after its primary: the alternates, "/" between them, and the derived mark if it ends so. -/
def dropDerived (post : List Tok) : List Tok × Bool :=
  match post.getLast? with
  | some (.kw .derived) => (post.dropLast, true)
  | _ => (post, false)

def parseAlts (pre post : List Tok) : Option Obj :=
  let bd := dropDerived post
  let sp := splitTok (.kw .slash) bd.1
  match (words? pre).bind (readingB S), (sp.1 :: sp.2).mapM fun p => (words? p).bind (readingB S) with
  | some r, some as => some (.readings r as bd.2)
  | _, _ => none

/-- A declaration or a reading: chosen by the first keyword, or by there being none. A sentence whose first keyword
is "and" is a rule whose consequent says "and" as its text, read at its connective (breakConn, parseRule). -/
def parseDecl (ts : List Tok) : Option Obj :=
  match breakKw ts with
  | (pre, some (.isASubtypeOf, post)) => do
    let a ← words? pre
    let b ← words? post
    pure (.subtype a b)
  | (pre, some (.objectifies, post)) =>
    match post.getLast? with
    | some (.kw .endQuote) => do
      let n ← words? pre
      let r ← (words? post.dropLast).bind (readingB S)
      pure (.objectifies n r)
    | _ => none
  | (pre, some (.isAValueType, [])) => (words? pre).map .valueType
  | (pre, some (.isAnEntityType, [])) => (entityPre pre).map fun p => .entityType p.1 p.2
  | (pre, some (.derived, [])) => ((words? pre).bind (readingB S)).map (.factType · true)
  | (pre, some (.ring k, [])) => ((words? pre).bind (readingB S)).map (.ring k)
  | (pre, some (.slash, post)) => parseAlts S pre post
  | (pre, some (.iff, post)) => parseRule S true pre post
  | (pre, some (.ifKw, post)) => parseRule S false pre post
  | (_, some (.andKw, _)) =>
    match breakConn ts with
    | some (i, pre, post) => parseRule S i pre post
    | none => none
  | (pre, none) =>
    match words? pre with
    | some w => (readingB S w).map (.factType · false)
    | none => parseFact S pre
  | _ => none

/-- Whether a For-each sentence is a choice: its noun, then a comma and "at most one of the following holds" or the
rest. -/
def choiceOpens (rest : List Tok) : Bool :=
  match (breakKw rest).2 with
  | some (.comma, .kw (.holds _) :: _) => true
  | _ => false

/-- A conjunction of facts, the word "and" between each two: each an atom. -/
def parseConj (ts : List Tok) : Option (List Atom) :=
  let p := splitTok (.word "and") ts
  (p.1 :: p.2).mapM (parseAtom S)

/-- After "For each": the noun, or two with "and" between them, a comma, how many of the following hold, and the
clauses, ";" between each two, each an atom: Halpin and Curland's exclusion and exclusive-or over roles. -/
def parseChoiceOf (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.comma, .kw (.holds h) :: post)) => do
    let w ← words? pre
    let (xs, x) ← andSplit [w]
    let p := splitTok (.kw .semi) post
    let as ← (p.1 :: p.2).mapM (parseAtom S)
    pure (.choiceOf h xs x as)
  | _ => none

/-- After "The data type of": the value type, "is" and its data type. -/
def parseDataType (rest : List Tok) : Option Obj :=
  match (words? rest).map List.reverse with
  | some (t :: "is" :: rn) => some (.dataType rn.reverse t)
  | _ => none

/-- After "No": a ring said of its noun. Its acyclic reading is the noun, then "may cycle back to itself via one or
more traversals through" and the fact type's reading; its irreflexive reading the noun and the predicate text, then
"itself", where the reading the noun, that text and the noun again segment into is that binary ring. -/
def parseNo (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.cyclesBack, post)) => do
    let a ← words? pre
    let r ← (words? post).bind (readingB S)
    if r.head = a then pure (.ring .acyclic r) else none
  | (pre, none) => do
    let w ← words? pre
    if w.getLast? = some "itself" then
      let (a, p) := S.nounSplit w.dropLast
      let r ← readingB S (a ++ p ++ a)
      if r = ⟨a, [(p, [], a)], []⟩ then pure (.ring .irreflexive r) else none
    else none
  | _ => none

/-- A possibility's clause: "for some", a noun and its subscript, a comma and a fact, or a fact. -/
def parseClause (c : List Tok) : Option (Option (Words × Option Nat) × Atom) :=
  match c with
  | .kw .forSome :: rest =>
    match breakKw rest with
    | (pre, some (.comma, post)) => do
      let b ← nameOf pre
      let a ← parseAtom S post
      pure (some b, a)
    | _ => none
  | c => (parseAtom S c).map (none, ·)

/-- A possibility's further clause: "that", then a clause. -/
def thatClause (c : List Tok) : Option (Option (Words × Option Nat) × Atom) :=
  match c with
  | .kw .that :: c' => parseClause S c'
  | _ => none

/-- After "It is possible that": clauses, "and that" between each two. -/
def parsePossible (ts : List Tok) : Option Obj := do
  let p := splitTok (.word "and") ts
  let c0 ← parseClause S p.1
  let cs ← p.2.mapM (thatClause S)
  pure (.possible (c0 :: cs))

/-- The tokens before the first subscript, the subscript and what follows it. -/
def breakSub : List Tok → Option (List Tok × Nat × List Tok)
  | [] => none
  | .sub n :: rest => some ([], n, rest)
  | t :: rest => (breakSub rest).map fun p => (t :: p.1, p.2)

/-- A ring constraint's fact said with subscripts, as its long form says each (`Function1 is superseded by
Function2`): the noun, the predicate text before the noun is said again, and the two subscripts. -/
def ringAtom (ts : List Tok) : Option (Words × Words × Nat × Nat) :=
  match breakSub ts with
  | some (x, i, rest) =>
    match rest.getLast? with
    | some (.sub j) => do
      let a ← words? x
      let w ← words? rest.dropLast
      let pr ← stripPrefix a.reverse w.reverse
      pure (a, pr.reverse, i, j)
    | _ => none
  | none => none

/-- Each of a ring constraint's antecedents said with subscripts. -/
def ringAtoms : List (List Tok) → Option (List (Words × Words × Nat × Nat))
  | [] => some []
  | t :: ts => do let x ← ringAtom t; let xs ← ringAtoms ts; pure (x :: xs)

/-- A consequent said "it is impossible that", and what follows that phrase. -/
def impOf : List Tok → Bool × List Tok
  | .kw .impossible :: c => (true, c)
  | c => (false, c)

/-- The ring constraint a long form's subscripts say: `If A1 R A2 then A2 R A1` symmetric, `If A1 R A2 then it is
impossible that A2 R A1` asymmetric, `If A1 R A2 and A2 R A3 then A1 R A3` transitive, and `If A1 R A2 and A2 R A3 then
it is impossible that A1 R A3` intransitive, as Halpin and NORMA verbalize them. -/
def ringOfPattern : List (Nat × Nat) → Bool → Nat × Nat → Option Ring
  | [(1, 2)], false, (2, 1) => some .symmetric
  | [(1, 2)], true, (2, 1) => some .asymmetric
  | [(1, 2), (2, 3)], false, (1, 3) => some .transitive
  | [(1, 2), (2, 3)], true, (1, 3) => some .intransitive
  | _, _, _ => none

/-- After a sentence's opening "If": a ring constraint's long form, its antecedents, "and" between each two, then
"then" and its consequent, each a fact of one homogeneous binary reading said with subscripts (ringAtom), the ring the
subscripts say (ringOfPattern). -/
def parseIfRing (rest : List Tok) : Option Obj :=
  match breakThen rest with
  | some (ante, cons) =>
    let (imp, c) := impOf cons
    let (a0, as) := splitTok (.kw .andKw) ante
    match ringAtoms (a0 :: as), ringAtom c with
    | some xs, some (a, p, i, j) =>
      if xs.all (fun x => x.1 == a && x.2.1 == p) then
        (ringOfPattern (xs.map fun x => (x.2.2.1, x.2.2.2)) imp (i, j)).map fun k => .ring k ⟨a, [(p, [], a)], []⟩
      else none
    | _, _ => none
  | none => none

/-- After "In each population of": the reading, a comma, "each", the nouns of the roles a uniqueness spans, a comma
between each two, and "combination occurs at most once", NORMA's wording of the uniqueness `Each A, B combination occurs
at most once in the population of` the reading says. -/
def parseInEach (rest : List Tok) : Option Obj :=
  match breakAt .comma rest with
  | some (pre, .word "each" :: post) =>
    match breakAt .combinationOnce post with
    | some (names, []) => do
      let r ← (words? pre).bind (readingB S)
      let (n0, ns) := splitTok (.kw .comma) names
      let ns ← allWords (n0 :: ns)
      pure (.combination ns r)
    | _ => none
  | _ => none

/-- The family is chosen by the keywords a sentence opens with, else by its first keyword; after "Each" or "For each",
an "or" says a disjunctive mandatory, and after "Each" a sentence the quantified family does not read is a mandatory
said of one role (parseDisjEach). -/
def parseCore : List Tok → Option Obj
  | .kw .each :: rest =>
    if Tok.kw .orKw ∈ rest then parseDisjEach S rest
    else match parseEach S rest with
      | some o => some o
      | none => parseDisjEach S rest
  | .kw .lbrace :: rest => parseExclusive rest
  | .kw .possibleValuesOf :: rest => parseValues rest
  | .kw .forEach :: rest =>
    if choiceOpens rest then (parseChoice rest).orElse fun _ => parseChoiceOf S rest
    else if Tok.kw .orKw ∈ rest then parseDisjFor S rest
    else if Tok.kw .ifKw ∈ rest then parseForEachIf S rest else parseForEach S rest
  | .kw .impossible :: rest => (parseConj S rest).map (.impossible false)
  | .kw .possible :: rest => parsePossible S rest
  | .kw .dataTypeOf :: rest => parseDataType rest
  | .kw .no :: rest => parseNo S rest
  | .kw .ifOpen :: rest => parseIfRing rest
  | .kw .inEachPopulationOf :: rest => parseInEach S rest
  | .kw .ifSome :: rest =>
    match parseSubset S rest with
    | some o => some o
    | none => parseIfThen S rest
  | ts => if isDRule ts then parseDRule S ts else parseDecl S ts

/-- A deontic modality opens the sentence, then a constraint; or the forbidden modality, then facts said together, a
prohibition. -/
def parseRaw : List Tok → Option Obj
  | .kw (.deon .forbidden) :: rest =>
    match parseConj S rest with
    | some as => some (.impossible true as)
    | none => (parseCore S rest).map (.deontic .forbidden)
  | .kw (.deon d) :: rest => (parseCore S rest).map (.deontic d)
  | ts => parseCore S ts

/-- The constraints, which a modality may govern. -/
def isConstraint : Obj → Bool
  | .exclusiveSubtypes .. | .values .. | .quantified .. | .combination .. | .ring .. | .choice .. | .forEach ..
  | .disj .. | .rule .. | .drule .. | .jrule .. | .choiceOf .. => true
  | _ => false

/-- A well-formed atom: its reading well formed, a term for each role, and its nouns and role texts said. -/
def atomOK (a : Atom) : Bool :=
  wfB S a.r && a.ts.length == a.r.mids.length + 1 && !a.r.head.isEmpty &&
    a.r.mids.all fun m => !m.1.isEmpty && !m.2.2.isEmpty

/-- An atom of a rule: each role said bare, "some" or "that" before its noun. -/
def unquantified (a : Atom) : Bool := a.ts.all fun t => match t.q with | .bare | .some | .that => true | _ => false

/-- An antecedent of a bound rule: each role said bare, "some" or "that" before its noun, or a denied antecedent's first
role said "no", which says its denial (`no Status is initial in that State Machine Definition`). -/
def anteOK (a : Bool × Atom) : Bool :=
  (a.2.ts.drop 1).all (fun t => match t.q with | .bare | .some | .that => true | _ => false) &&
    match (a.2.ts.headD {}).q with
    | .bare | .some | .that => true
    | .no => a.1
    | _ => false

/-- An atom of facts said together or of a possibility: no role said with a quantifier, or "no". -/
def uncounted (a : Atom) : Bool := a.ts.all fun t => match t.q with | .quant _ | .no => false | _ => true

/-- Facts that say a role "the same" say one "more than one": the same instance is said against more than one. -/
def sameAgainstMore (as : List Atom) : Bool :=
  !(as.any fun a => a.ts.any (·.q == .theSame)) || as.any fun a => a.ts.any (·.q == .moreThanOne)

/-- The nouns of a reading's roles, in its order. -/
def BReading.nouns (r : BReading) : List Words := r.head :: r.mids.map (·.2.2)

/-- The role of an atom its noun is said "that" at: the first whose noun is the noun and whose term is "that". -/
def thatAt (x : Words) (a : Atom) : Option Nat := (a.r.nouns.zip a.ts).findIdx? fun p => p.1 == x && p.2.q == .that

/-- The role of a disjunctive mandatory's clause its noun plays: the first, said "Each", or the one said "that". -/
def disjRole (each : Bool) (x : Words) (a : Atom) : Option Nat := if each then some 0 else thatAt x a

/-- A For-each sentence's atom: each role said "that" before its noun but one, said with a quantifier or "some", no
role with a subscript or a value, and the nouns said "that" the sentence's nouns, or those and the noun said with the
quantifier, which an external uniqueness's clause says "that" where its reading's first role is another's (`For each
Status and Predicate, at most one Transition is from that Status and that Predicate is performed during that
Transition`). -/
def spans (ns : List Words) (a : Atom) : Bool :=
  let free := ((a.r.nouns.zip a.ts).filter fun p => p.2.q != .that).map (·.1)
  let thats := ((a.r.nouns.zip a.ts).filter fun p => p.2.q == .that).map (·.1)
  (a.ts.filter fun t => t.q != .that).length == 1 &&
    (a.ts.all fun t => t.sub.isNone && t.val.isNone && t.q != .bare) &&
    (thats.isPerm ns || (thats.filter fun n => !free.contains n).isPerm ns)

/-- A clause of a choice over roles: no role said with a subscript or a value, each said "that" or "some", and the nouns
said "that" the For-each sentence's nouns. -/
def choiceAtom (ns : List Words) (a : Atom) : Bool :=
  (a.ts.all fun t => t.sub.isNone && t.val.isNone && (t.q == .that || t.q == .some)) &&
    (((a.r.nouns.zip a.ts).filter fun p => p.2.q == .that).map (·.1)).isPerm ns

/-- The well-formed objects, as the segmentation judges their nouns and readings. -/
def wf : Obj → Bool
  | .entityType n _ => S.nounOK n
  | .valueType n => S.nounOK n
  | .subtype a b => S.nounOK a && S.nounOK b
  | .objectifies n r => S.nounOK n && wfB S r
  | .exclusiveSubtypes subs sup => decide (2 ≤ subs.length) && subs.all S.nounOK && S.nounOK sup
  | .values n vs => S.nounOK n && !vs.isEmpty
  | .fact r vs => wfB S r && vs.length == r.mids.length + 1
  | .factType r _ => wfB S r
  | .readings r as _ => wfB S r && !as.isEmpty && as.all (wfB S)
  | .quantified _ a p adj b t => S.pairOK a p && !p.isEmpty && S.pairOK b t && !adj.contains "-" &&
    (adj.isEmpty || S.textOK adj (b ++ t))
  | .combination ns r => decide (2 ≤ ns.length) && ns.all S.nounOK && wfB S r
  | .ring _ r => wfB S r
  | .choice _ x cs => S.nounOK x && decide (2 ≤ cs.length) && cs.all (fun c => !c.isEmpty)
  | .forEach xs x a => (x :: xs).all (fun n => S.nounOK n && !n.contains "and") && atomOK S a && spans (xs ++ [x]) a
  | .disj e x as =>
    (decide (2 ≤ as.length) || e && as.length == 1 && (parseEach S (ws x ++ as.flatMap restToks)).isNone) &&
      as.all (atomOK S) && S.nounOK x &&
      as.all fun a => (disjRole e x a).any (someRest · a) && (!e || a.r.head == x && a.ts.headD {} == {})
  | .rule _ c as => wfB S c && !as.isEmpty && as.all (fun a => wfB S a.2)
  | .deontic _ o => isConstraint o && wf o
  | .drule _ c as => atomOK S c && !as.isEmpty && as.all (fun a => atomOK S a.2) &&
    ((atomToks c).any bindTok || as.any fun a => (atomToks a.2).any bindTok) &&
    unquantified c && as.all anteOK
  | .jrule _ cs as => decide (2 ≤ cs.length) && cs.all (atomOK S) && !as.isEmpty && as.all (fun a => atomOK S a.2) &&
    ((cs.any fun c => (atomToks c).any bindTok) || as.any fun a => (atomToks a.2).any bindTok) &&
    cs.all unquantified && as.all anteOK
  | .agg _ c v _ x as => atomOK S c && !as.isEmpty && as.all (fun a => atomOK S a.2) && !v.1.isEmpty &&
    !x.1.isEmpty && unquantified c && as.all anteOK
  | .impossible _ as => !as.isEmpty && as.all (atomOK S) && as.all uncounted &&
    as.all (fun a => !(atomToks a).contains (.word "and")) && sameAgainstMore as
  | .choiceOf _ xs x as => decide (xs.length ≤ 1) && (x :: xs).all (fun n => S.nounOK n && !n.contains "and") &&
    decide (2 ≤ as.length) && as.all (atomOK S) && as.any (fun a => decide (2 ≤ a.ts.length)) &&
    as.all (choiceAtom (xs ++ [x]))
  | .dataType n t => S.nounOK n && !t.isEmpty
  | .possible cs => !cs.isEmpty && cs.all (fun c => atomOK S c.2) && cs.all (fun c => uncounted c.2) &&
    cs.all (fun c => !(clauseToks c).contains (.word "and")) && cs.all (fun c => c.2.ts.any (·.q == .moreThanOne)) &&
    cs.all fun c => match c.1 with
      | some b => S.nounOK b.1 && (c.2.r.nouns.zip c.2.ts).any fun p => p.1 == b.1 && p.2.q == .that && p.2.sub == b.2
      | none => true

/-- parse: the parser's object where it is well formed. -/
def parse (ts : List Tok) : Option Obj :=
  match parseRaw S ts with
  | some o => if wf S o then some o else none
  | none => none

/-- Whether a sentence opens with a keyword the dispatch reads: a modality, or a family's opening phrase. -/
def opens : List Tok → Bool
  | .kw .each :: _ | .kw .lbrace :: _ | .kw .possibleValuesOf :: _ | .kw .forEach :: _ | .kw .ifSome :: _
  | .kw (.deon _) :: _ | .kw .impossible :: _ | .kw .possible :: _ | .kw .dataTypeOf :: _ | .kw .no :: _
  | .kw .ifOpen :: _ | .kw .inEachPopulationOf :: _ => true
  | _ => false

theorem opens_ws (w : Words) (rest : List Tok) (h : opens rest = false) : opens (ws w ++ rest) = false := by
  cases w with
  | nil => simpa [ws] using h
  | cons x xs => simp [ws, opens]

theorem parseCore_decl {ts : List Tok} (h : opens ts = false) (h2 : isDRule ts = false) :
    parseCore S ts = parseDecl S ts := by
  unfold parseCore
  split <;> simp_all [opens]

theorem parseCore_drule {ts : List Tok} (h : opens ts = false) (h2 : isDRule ts = true) :
    parseCore S ts = parseDRule S ts := by
  unfold parseCore
  split <;> simp_all [opens]

theorem parseRaw_core {ts : List Tok} (h : ∀ d rest, ts ≠ .kw (.deon d) :: rest) :
    parseRaw S ts = parseCore S ts := by
  unfold parseRaw
  split
  · exact absurd rfl (h _ _)
  · exact absurd rfl (h _ _)
  · rfl

theorem sepBy_mem {sep x : Tok} {l : List (List Tok)} (h : x ∈ sepBy sep l) : x = sep ∨ ∃ c ∈ l, x ∈ c := by
  cases l with
  | nil => simp [sepBy] at h
  | cons c cs =>
    simp only [sepBy, List.mem_append, List.mem_flatMap, List.mem_cons] at h
    rcases h with h | ⟨c', hc', h | h⟩
    · exact Or.inr ⟨c, by simp, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c', by simp [hc'], h⟩

theorem kw_not_mem_sepBy_ws (k sep : Kw) (hk : k ≠ sep) (l : List Words) :
    .kw k ∉ sepBy (.kw sep) (l.map ws) := by
  intro h
  rcases sepBy_mem h with e | ⟨c, hc, hx⟩
  · exact hk (by simpa using e)
  · simp only [List.mem_map] at hc
    obtain ⟨w, _, rfl⟩ := hc
    exact ws_no_kw w k hx

theorem two_le {l : List α} (h : 2 ≤ l.length) : ∃ x y rest, l = x :: y :: rest := by
  match l, h with
  | x :: y :: rest, _ => exact ⟨x, y, rest, rfl⟩

theorem no_kw_chunks (k : Kw) (l : List Words) : ∀ y ∈ l.map ws, .kw k ∉ y := by
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨w, _, rfl⟩ := hy
  exact ws_no_kw w k

theorem no_semi_clauses (x : Words) (cs : List Words) : ∀ y ∈ cs.map (clause x), .kw .semi ∉ y := by
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨c, _, rfl⟩ := hy
  intro hm
  simp only [clause, List.mem_cons] at hm
  rcases hm with e | hm
  · simp at e
  · exact ws_no_kw _ _ hm

theorem anteOf_ante (a : Bool × BReading) (h : wfB S a.2 = true) : anteOf S (ante a) = some a := by
  obtain ⟨neg, r⟩ := a
  cases neg with
  | true => simp [ante, anteOf, words_ws, readingB_words S r h]
  | false =>
    simp only [ante, Bool.false_eq_true, ite_false, List.nil_append]
    unfold anteOf
    split
    · rename_i rest e
      exact absurd (e ▸ List.mem_cons_self : Tok.kw .notTrue ∈ ws r.words) (ws_no_kw _ _)
    · simp [words_ws, readingB_words S r h]

theorem antes_map (as : List (Bool × BReading)) (h : ∀ a ∈ as, wfB S a.2 = true) :
    antes S (as.map ante) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [antes, anteOf_ante S a (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

theorem no_and_antes (as : List (Bool × BReading)) : ∀ y ∈ as.map ante, .kw .andKw ∉ y := by
  intro y hy hm
  simp only [List.mem_map] at hy
  obtain ⟨⟨neg, r⟩, _, rfl⟩ := hy
  simp only [ante, List.mem_append] at hm
  rcases hm with hm | hm
  · cases neg <;> simp at hm
  · exact ws_no_kw _ _ hm

/-- The round trip for everything but a modality: a well-formed object's primary reading parses back to it. -/
theorem wordsOf_ws (w : Words) : wordsOf (ws w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simpa [wordsOf, ws] using ih

theorem litsOf_ws (w : Words) : litsOf (ws w) = [] := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [litsOf, ws]

theorem wordsOf_append (a b : List Tok) : wordsOf (a ++ b) = wordsOf a ++ wordsOf b := by
  simp [wordsOf, List.filterMap_append]

theorem litsOf_append (a b : List Tok) : litsOf (a ++ b) = litsOf a ++ litsOf b := by
  simp [litsOf, List.filterMap_append]

theorem wordsOf_lit (v : String) (rest : List Tok) : wordsOf (.lit v :: rest) = wordsOf rest := by
  simp [wordsOf]

theorem litsOf_lit (v : String) (rest : List Tok) : litsOf (.lit v :: rest) = v :: litsOf rest := by
  simp [litsOf]

theorem wordsOf_zip (ms : List (Words × Words)) (vs : List String) (h : vs.length = ms.length) :
    wordsOf ((ms.zip vs).flatMap fun p => ws (p.1.1 ++ p.1.2) ++ [.lit p.2]) = ms.flatMap fun m => m.1 ++ m.2 := by
  induction ms generalizing vs with
  | nil => simp [wordsOf]
  | cons m ms ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.flatMap_cons, wordsOf_append, ih vs h, wordsOf_ws]
      simp [wordsOf]

theorem litsOf_zip (ms : List (Words × Words)) (vs : List String) (h : vs.length = ms.length) :
    litsOf ((ms.zip vs).flatMap fun p => ws (p.1.1 ++ p.1.2) ++ [.lit p.2]) = vs := by
  induction ms generalizing vs with
  | nil => cases vs with
    | nil => simp [litsOf]
    | cons v vs => simp at h
  | cons m ms ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.flatMap_cons, litsOf_append, ih vs h, litsOf_ws]
      simp [litsOf]

theorem wordsOf_factToks (r : BReading) (vs : List String) (h : vs.length = r.mids.length + 1) :
    wordsOf (factToks r vs) = r.words := by
  obtain ⟨v0, vt, rfl⟩ : ∃ v0 vt, vs = v0 :: vt := by
    cases vs with
    | nil => simp at h
    | cons v0 vt => exact ⟨v0, vt, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at h
  have hl : vt.length = r.unbind.mids.length := by simp [BReading.unbind, h]
  unfold factToks
  rw [wordsOf_append, wordsOf_ws, wordsOf_lit, wordsOf_append, List.tail_cons, wordsOf_zip _ _ hl, wordsOf_ws]
  simp [BReading.words, Reading.words, List.append_assoc]

theorem litsOf_factToks (r : BReading) (vs : List String) (h : vs.length = r.mids.length + 1) :
    litsOf (factToks r vs) = vs := by
  obtain ⟨v0, vt, rfl⟩ : ∃ v0 vt, vs = v0 :: vt := by
    cases vs with
    | nil => simp at h
    | cons v0 vt => exact ⟨v0, vt, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at h
  have hl : vt.length = r.unbind.mids.length := by simp [BReading.unbind, h]
  unfold factToks
  rw [litsOf_append, litsOf_ws, litsOf_lit, litsOf_append, List.tail_cons, litsOf_zip _ _ hl, litsOf_ws]
  simp

theorem breakKw_nokw (l : List Tok) (h : ∀ k, .kw k ∉ l) : breakKw l = (l, none) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    have hr : ∀ k, .kw k ∉ rest := fun k hk => h k (List.mem_cons_of_mem _ hk)
    cases t with
    | kw k => exact absurd List.mem_cons_self (h k)
    | word w => simp [breakKw, ih hr]
    | ref m => simp [breakKw, ih hr]
    | sub n => simp [breakKw, ih hr]
    | lit v => simp [breakKw, ih hr]

theorem factToks_nokw (r : BReading) (vs : List String) : ∀ k, .kw k ∉ factToks r vs := by
  intro k hk
  simp [factToks, ws, List.mem_flatMap] at hk

theorem words?_lit (w : Words) (v : String) (rest : List Tok) : words? (ws w ++ .lit v :: rest) = none := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, words?] at ih ⊢; simp [ih]

theorem mem_sepBy_of {sep t : Tok} {c : List Tok} {l : List (List Tok)} (hc : c ∈ l) (ht : t ∈ c) :
    t ∈ sepBy sep l := by
  cases l with
  | nil => simp at hc
  | cons x xs =>
    simp only [sepBy, List.mem_append, List.mem_flatMap, List.mem_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl ht
    · exact Or.inr ⟨c, hc, Or.inr ht⟩

theorem opens_factToks (r : BReading) (vs : List String) : opens (factToks r vs) = false :=
  opens_ws _ _ rfl

theorem any_sepBy (p : Tok → Bool) (sep : Tok) (hs : p sep = false) (l : List (List Tok)) :
    (sepBy sep l).any p = l.any (·.any p) := by
  cases l with
  | nil => rfl
  | cons x xs => simp [sepBy, List.any_append, List.any_flatMap, hs]

theorem isDRule_of_noBind {l : List Tok} (h : l.any bindTok = false) : isDRule l = false := by
  simp [isDRule, h]

theorem isDRule_of_noConn {l : List Tok} (h : l.any connTok = false) : isDRule l = false := by
  simp [isDRule, h]

theorem any_conn_nokw (l : List Tok) (h : ∀ k, .kw k ∉ l) : l.any connTok = false := by
  rw [List.any_eq_false]
  intro x hx
  cases x with
  | kw k => exact absurd hx (h k)
  | _ => simp [connTok]

theorem atomTok_conn {x : Tok} (h : atomTok x = true) : connTok x = false := by
  cases x with
  | kw k => cases k <;> simp_all [atomTok, connTok]
  | _ => rfl

theorem atomTok_ne {x : Tok} (h : atomTok x = true) (k : Kw) (hk : atomTok (.kw k) = false) : x ≠ .kw k := by
  rintro rfl
  rw [h] at hk
  cases hk

theorem qToks_all (q : Q) : ∀ x ∈ qToks q, atomTok x = true := by
  cases q <;> simp [qToks, atomTok]

theorem afterToks_all (t : Term) : ∀ x ∈ afterToks t, atomTok x = true := by
  obtain ⟨q, s, v⟩ := t
  cases s <;> cases v <;> simp [afterToks, atomTok]

theorem ws_all (w : Words) : ∀ x ∈ ws w, atomTok x = true := by
  simp [ws, atomTok]

theorem midToks_all (m : Words × Words × Words) (t : Term) : ∀ x ∈ midToks m t, atomTok x = true := by
  intro x hx
  simp only [midToks, List.mem_append] at hx
  rcases hx with h | h | h | h
  · exact ws_all _ x h
  · exact qToks_all _ x h
  · exact ws_all _ x h
  · exact afterToks_all _ x h

theorem atomToks_all (a : Atom) : ∀ x ∈ atomToks a, atomTok x = true := by
  intro x hx
  simp only [atomToks, List.mem_append, List.mem_flatMap] at hx
  rcases hx with h | h | h | ⟨p, _, h⟩ | h
  · exact qToks_all _ x h
  · exact ws_all _ x h
  · exact afterToks_all _ x h
  · exact midToks_all _ _ x h
  · exact ws_all _ x h

theorem breakConn_append (x rest : List Tok) (i : Bool) (hx : ∀ t ∈ x, connTok t = false) :
    breakConn (x ++ .kw (if i then .iff else .ifKw) :: rest) = some (i, x, rest) := by
  induction x with
  | nil => cases i <;> simp [breakConn]
  | cons t ts ih =>
    have ht := hx t List.mem_cons_self
    have h1 : t ≠ .kw .iff := by rintro rfl; simp [connTok] at ht
    have h2 : t ≠ .kw .ifKw := by rintro rfl; simp [connTok] at ht
    simp [breakConn, h1, h2, ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))]

theorem takeWords_ws (w : Words) (rest : List Tok) : takeWords w.length (ws w ++ rest) = some rest := by
  induction w with
  | nil => rfl
  | cons x xs ih => simpa [ws, takeWords] using ih

theorem wordy_ws {w : Words} (hw : w ≠ []) (rest : List Tok) : wordy (ws w ++ rest) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs => simp [ws, wordy]

theorem optQ_qToks (q : Q) (X : List Tok) (hX : wordy X) : optQ (qToks q ++ X) = (q, X) := by
  cases q with
  | bare =>
    simp only [qToks, List.nil_append]
    match X, hX with
    | [], _ => rfl
    | .word _ :: _, _ => rfl
  | some => rfl
  | that => rfl
  | quant _ => rfl
  | moreThanOne => rfl
  | theSame => rfl
  | no => rfl

theorem termAt_after (q : Q) (t : Term) (X : List Tok) (hX : wordy X) :
    termAt q (afterToks t ++ X) = (⟨q, t.sub, t.val⟩, X) := by
  obtain ⟨tq, s, v⟩ := t
  match X, hX with
  | [], _ => cases s <;> cases v <;> rfl
  | .word _ :: _, _ => cases s <;> cases v <;> rfl

theorem wordsOf_qToks (q : Q) : wordsOf (qToks q) = [] := by cases q <;> rfl

theorem wordsOf_after (t : Term) : wordsOf (afterToks t) = [] := by
  obtain ⟨q, s, v⟩ := t
  cases s <;> cases v <;> rfl

theorem wordsOf_mid (m : Words × Words × Words) (t : Term) :
    wordsOf (midToks m t) = m.1 ++ (hyph m.2.1 ++ m.2.2) := by
  simp [midToks, wordsOf_append, wordsOf_ws, wordsOf_qToks, wordsOf_after]

theorem wordsOf_mids (ms : List (Words × Words × Words)) (tt : List Term) (h : tt.length = ms.length) :
    wordsOf ((ms.zip tt).flatMap fun p => midToks p.1 p.2) = ms.flatMap fun m => m.1 ++ (hyph m.2.1 ++ m.2.2) := by
  induction ms generalizing tt with
  | nil => simp [wordsOf]
  | cons m ms ih =>
    cases tt with
    | nil => simp at h
    | cons t tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.flatMap_cons, wordsOf_append, wordsOf_mid, ih tt h]

theorem wordsOf_atomToks (a : Atom) (h : a.ts.length = a.r.mids.length + 1) : wordsOf (atomToks a) = a.r.words := by
  obtain ⟨r, ts⟩ := a
  obtain ⟨t0, tt, rfl⟩ : ∃ t0 tt, ts = t0 :: tt := by
    cases ts with
    | nil => simp at h
    | cons t0 tt => exact ⟨t0, tt, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at h
  simp only [atomToks, List.headD_cons, List.tail_cons, wordsOf_append, wordsOf_qToks, wordsOf_ws, wordsOf_after,
    wordsOf_mids _ _ h]
  simp [BReading.words, BReading.unbind, Reading.words, List.flatMap_map, List.append_assoc]

theorem wordy_mids (ms : List (Words × Words × Words)) (tt : List Term) (X : List Tok)
    (hm : ∀ m ∈ ms, m.1 ≠ []) (hX : wordy X) : wordy (((ms.zip tt).flatMap fun p => midToks p.1 p.2) ++ X) := by
  cases ms with
  | nil => simpa using hX
  | cons m ms =>
    cases tt with
    | nil => simpa using hX
    | cons t tt =>
      simp only [List.zip_cons_cons, List.flatMap_cons, midToks, List.append_assoc]
      exact wordy_ws (hm m List.mem_cons_self) _

theorem midsOf_zip (ms : List (Words × Words × Words)) (tt : List Term) (X : List Tok)
    (hl : tt.length = ms.length) (hm : ∀ m ∈ ms, m.1 ≠ [] ∧ m.2.2 ≠ []) (hX : wordy X) :
    midsOf ms (((ms.zip tt).flatMap fun p => midToks p.1 p.2) ++ X) = some (tt, X) := by
  induction ms generalizing tt with
  | nil =>
    cases tt with
    | nil => rfl
    | cons t tt => simp at hl
  | cons m ms ih =>
    cases tt with
    | nil => simp at hl
    | cons t tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hm' : ∀ m ∈ ms, m.1 ≠ [] ∧ m.2.2 ≠ [] := fun m' h' => hm m' (List.mem_cons_of_mem _ h')
      have ⟨_, hn⟩ := hm m List.mem_cons_self
      have hN : hyph m.2.1 ++ m.2.2 ≠ [] := by simp [hn]
      have hrest := wordy_mids ms tt X (fun m' h' => (hm' m' h').1) hX
      have e : ((m :: ms).zip (t :: tt)).flatMap (fun p => midToks p.1 p.2) ++ X =
          ws m.1 ++ (qToks t.q ++ (ws (hyph m.2.1 ++ m.2.2) ++ (afterToks t ++
            (((ms.zip tt).flatMap fun p => midToks p.1 p.2) ++ X)))) := by
        simp [midToks, List.append_assoc]
      rw [e, midsOf]
      rw [takeWords_ws]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [optQ_qToks _ _ (wordy_ws hN _)]
      try simp only []
      rw [takeWords_ws]
      simp only [Option.bind_some]
      rw [termAt_after _ _ _ hrest]
      try simp only []
      rw [ih tt hl hm']
      rfl

theorem termsOf_atomToks (a : Atom) (hl : a.ts.length = a.r.mids.length + 1) (hh : a.r.head ≠ [])
    (hm : ∀ m ∈ a.r.mids, m.1 ≠ [] ∧ m.2.2 ≠ []) : termsOf a.r (atomToks a) = some a.ts := by
  obtain ⟨r, ts⟩ := a
  obtain ⟨t0, tt, rfl⟩ : ∃ t0 tt, ts = t0 :: tt := by
    cases ts with
    | nil => simp at hl
    | cons t0 tt => exact ⟨t0, tt, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
  have hrest := wordy_mids r.mids tt (ws r.tail) (fun m' h' => (hm m' h').1) (by
    cases ht : r.tail with
    | nil => simp [ws, wordy]
    | cons x xs => simp [ws, wordy])
  simp only [atomToks, List.headD_cons, List.tail_cons, termsOf]
  rw [optQ_qToks _ _ (wordy_ws hh _)]
  try simp only []
  rw [takeWords_ws]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [termAt_after _ _ _ hrest]
  try simp only []
  rw [midsOf_zip _ _ _ hl hm (by
    cases ht : r.tail with
    | nil => simp [ws, wordy]
    | cons x xs => simp [ws, wordy])]
  simp only [Option.bind_some]
  have := takeWords_ws r.tail []
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem parseAtom_atomToks (a : Atom) (h : atomOK S a = true) : parseAtom S (atomToks a) = some a := by
  simp only [atomOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hl⟩, hh⟩, hm⟩ := h
  have hm' : ∀ m ∈ a.r.mids, m.1 ≠ [] ∧ m.2.2 ≠ [] := by
    intro m hmem
    have := hm m hmem
    simpa using this
  unfold parseAtom
  rw [wordsOf_atomToks a hl, readingB_words S a.r hw]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [termsOf_atomToks a hl hh hm']
  simp

/-- An atom whose tokens open with "no" says its first role "no", where its reading's head is said. -/
theorem noFirst_of_atomToks {a : Atom} (hh : a.r.head ≠ []) {rest : List Tok} (e : atomToks a = .kw .no :: rest) :
    noFirst a = true := by
  obtain ⟨w, ws', hw⟩ : ∃ w ws', a.r.head = w :: ws' := by
    cases h' : a.r.head with
    | nil => exact absurd h' hh
    | cons w ws' => exact ⟨w, ws', rfl⟩
  unfold noFirst
  simp only [atomToks, hw] at e
  generalize (a.ts.headD {}).q = q at e ⊢
  cases q <;> simp_all [qToks, ws]

/-- An atom that says its first role "no" opens with it. -/
theorem atomToks_of_noFirst {a : Atom} (h : noFirst a = true) : atomToks a = .kw .no :: (atomToks a).tail := by
  unfold noFirst at h
  simp only [beq_iff_eq] at h
  unfold atomToks
  rw [h]
  rfl

theorem danteOf_no (rest : List Tok) : danteOf S (.kw .no :: rest) = (parseAtom S (.kw .no :: rest)).map (true, ·) :=
  rfl

theorem danteOf_danteToks (a : Bool × Atom) (h : atomOK S a.2 = true) (hn : anteOK a = true) :
    danteOf S (danteToks a) = some a := by
  obtain ⟨neg, at'⟩ := a
  have hh : at'.r.head ≠ [] := by
    simp only [atomOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact h.1.2
  cases neg with
  | true =>
    cases hf : noFirst at' with
    | false => simp [danteToks, danteOf, hf, parseAtom_atomToks S at' h]
    | true =>
      have e := atomToks_of_noFirst hf
      have hd : danteToks (true, at') = atomToks at' := by simp [danteToks, hf]
      rw [hd, e, danteOf_no, ← e]
      simp [parseAtom_atomToks S at' h]
  | false =>
    have hf : noFirst at' = false := by
      simp only [anteOK, Bool.and_eq_true] at hn
      unfold noFirst
      revert hn
      generalize (at'.ts.headD {}).q = q
      cases q <;> simp
    simp only [danteToks, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    unfold danteOf
    split
    · rename_i rest e
      have hmem : Tok.kw .notTrue ∈ atomToks at' := e ▸ List.mem_cons_self
      exact absurd rfl (atomTok_ne (atomToks_all at' _ hmem) .notTrue (by decide))
    · rename_i rest e
      exact absurd (noFirst_of_atomToks hh e) (by simp [hf])
    · simp [parseAtom_atomToks S at' h]

theorem dantes_map (as : List (Bool × Atom)) (h : ∀ a ∈ as, atomOK S a.2 = true) (hn : ∀ a ∈ as, anteOK a = true) :
    (as.map danteToks).mapM (danteOf S) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [danteOf_danteToks S a (h a (by simp)) (hn a (by simp)), ih (fun b hb => h b (by simp [hb]))
      (fun b hb => hn b (by simp [hb]))]

theorem dantes_comp (as : List (Bool × Atom)) (h : ∀ a ∈ as, atomOK S a.2 = true) (hn : ∀ a ∈ as, anteOK a = true) :
    as.mapM (danteOf S ∘ danteToks) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [danteOf_danteToks S a (h a (by simp)) (hn a (by simp)), ih (fun b hb => h b (by simp [hb]))
      (fun b hb => hn b (by simp [hb]))]

/-- A rule's consequent, each role said bare, "some" or "that", does not say its first role "no". -/
theorem headQ_of_unquantified {a : Atom} (h : unquantified a = true) : (a.ts.headD {}).q ≠ .no := by
  unfold unquantified at h
  cases e : a.ts with
  | nil => simp
  | cons t ts =>
    rw [e] at h
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.headD_cons]
    intro hq
    rw [hq] at h
    simp at h

theorem no_and_dantes (as : List (Bool × Atom)) : ∀ y ∈ as.map danteToks, .kw .andKw ∉ y := by
  intro y hy hm
  simp only [List.mem_map] at hy
  obtain ⟨⟨neg, a⟩, _, rfl⟩ := hy
  simp only [danteToks, List.mem_append] at hm
  rcases hm with hm | hm
  · cases neg <;> simp at hm
  · exact atomTok_ne (atomToks_all a _ hm) .andKw (by decide) rfl

theorem breakKw_kw_mem : ∀ {ts pre post : List Tok} {k : Kw}, breakKw ts = (pre, some (k, post)) → Tok.kw k ∈ ts
  | [], _, _, _, h => by simp [breakKw] at h
  | t :: rest, pre, post, k, h => by
    cases t with
    | kw k' =>
      simp only [breakKw, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact List.mem_cons_self
    | _ =>
      simp only [breakKw, Prod.mk.injEq] at h
      exact List.mem_cons_of_mem _ (breakKw_kw_mem (Prod.ext rfl h.2))

theorem breakAgg_none {ts : List Tok} (h : ∀ f, Tok.kw (.aggOf f) ∉ ts) : breakAgg ts = none := by
  unfold breakAgg
  split
  · rename_i pre f post he
    exact absurd (breakKw_kw_mem he) (h f)
  · rfl

/-- No antecedent's tokens say a fold. -/
theorem danteToks_no_agg (a : Bool × Atom) (f : Fold) : Tok.kw (.aggOf f) ∉ danteToks a := by
  intro hm
  obtain ⟨neg, at'⟩ := a
  simp only [danteToks, List.mem_append] at hm
  rcases hm with hm | hm
  · cases neg <;> simp at hm
  · exact atomTok_ne (atomToks_all at' _ hm) (.aggOf f) rfl rfl

theorem breakKw_noKw (x rest : List Tok) (k : Kw) (hx : ∀ t ∈ x, ∀ k', t ≠ .kw k') :
    breakKw (x ++ .kw k :: rest) = (x, some (k, rest)) := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
    have ht := hx t List.mem_cons_self
    have ih' := ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))
    cases t with
    | kw k' => exact absurd rfl (ht k')
    | _ => simp [breakKw, ih']

theorem nameToks_noKw (n : Words × Option Nat) : ∀ t ∈ nameToks n, ∀ k, t ≠ .kw k := by
  obtain ⟨w, sub⟩ := n
  intro t ht k e
  subst e
  cases sub <;> simp [nameToks, ws] at ht

theorem nameOf_nameToks (n : Words × Option Nat) : nameOf (nameToks n) = some n := by
  obtain ⟨w, sub⟩ := n
  cases sub with
  | some k => simp [nameOf, nameToks, words_ws]
  | none =>
    simp only [nameToks, List.append_nil, nameOf]
    have hl : ∀ k, (ws w).getLast? ≠ some (.sub k) := by
      intro k e
      have := List.mem_of_getLast? e
      simp [ws] at this
    split
    · rename_i k e; exact absurd e (hl k)
    · simp [words_ws]

theorem breakAgg_aggToks (v : Words × Option Nat) (f : Fold) (x : Words × Option Nat) :
    breakAgg (aggToks v f x) = some (v, f, x) := by
  simp [breakAgg, aggToks, breakKw_noKw _ _ _ (nameToks_noKw v), nameOf_nameToks]

theorem no_and_aggToks (v : Words × Option Nat) (f : Fold) (x : Words × Option Nat) :
    .kw .andKw ∉ aggToks v f x := by
  intro hm
  simp only [aggToks, List.mem_append, List.mem_cons] at hm
  rcases hm with hm | hm | hm
  · exact nameToks_noKw v _ hm .andKw rfl
  · cases hm
  · exact nameToks_noKw x _ hm .andKw rfl

theorem alts_mapM (as : List BReading) (h : ∀ a ∈ as, wfB S a = true) :
    (as.map fun x => ws x.words).mapM (fun p => (words? p).bind (readingB S)) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [words_ws, readingB_words S a (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

theorem mem_sepBy_ws {x : Tok} : ∀ (L : List BReading), x ∈ sepBy (.kw .slash) (L.map fun y => ws y.words) →
    x = .kw .slash ∨ ∃ w, x = .word w
  | [], h => by simp [sepBy] at h
  | a :: as, h => by
    simp only [List.map_cons, sepBy, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons] at h
    rcases h with h | ⟨_, ⟨y, _, rfl⟩, h | h⟩
    · simp [ws] at h; obtain ⟨w, _, rfl⟩ := h; exact Or.inr ⟨w, rfl⟩
    · exact Or.inl h
    · simp [ws] at h; obtain ⟨w, _, rfl⟩ := h; exact Or.inr ⟨w, rfl⟩

theorem parseAlts_verbalize (r a0 : BReading) (rest : List BReading) (d : Bool) (hr : wfB S r = true)
    (ha : ∀ a ∈ a0 :: rest, wfB S a = true) :
    parseAlts S (ws r.words) (sepBy (.kw .slash) ((a0 :: rest).map fun x => ws x.words) ++
      (if d then [.kw .derived] else [])) = some (.readings r (a0 :: rest) d) := by
  have hs : splitTok (.kw .slash) (sepBy (.kw .slash) ((a0 :: rest).map fun x => ws x.words)) =
      (ws a0.words, rest.map fun x => ws x.words) := by
    have := splitTok_sepBy (.kw .slash) (ws a0.words) (rest.map fun x => ws x.words) (by
      intro y hy; simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨z, _, rfl⟩ <;> simp [ws])
    simpa using this
  have hm := alts_mapM S (a0 :: rest) ha
  simp only [List.map_cons] at hm
  have hd : dropDerived (sepBy (.kw .slash) ((a0 :: rest).map fun x => ws x.words) ++
      (if d then [.kw .derived] else [])) = (sepBy (.kw .slash) ((a0 :: rest).map fun x => ws x.words), d) := by
    cases d with
    | true => simp [dropDerived]
    | false =>
      simp only [dropDerived, Bool.false_eq_true, ite_false, List.append_nil]
      split
      · rename_i hx
        rcases mem_sepBy_ws (a0 :: rest) (List.mem_of_getLast? hx) with h | ⟨w, h⟩ <;> cases h
      · rfl
  simp only [parseAlts, hd]
  rw [hs]
  simp [words_ws, readingB_words S r hr, hm]

theorem breakAnd_none : ∀ (w : Words), w.contains "and" = false → breakAnd w = none
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hc : c ≠ "and" := fun e => h.1 e.symm
    simp [breakAnd, hc, breakAnd_none rest h.2]

theorem breakAnd_split : ∀ (y x : Words), y.contains "and" = false → breakAnd (y ++ "and" :: x) = some (y, x)
  | [], _, _ => by simp [breakAnd]
  | c :: rest, x, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hc : c ≠ "and" := fun e => h.1 e.symm
    simp [breakAnd, hc, breakAnd_split rest x h.2]

theorem andWords_cons (xs : List Words) (x : Words) : ∃ w ws', andWords xs x = w :: ws' := by
  match xs with
  | [] => exact ⟨x, [], rfl⟩
  | [y] => exact ⟨_, [], rfl⟩
  | y :: z :: rest => exact ⟨y, _, rfl⟩

/-- A For-each sentence's nouns come back from the chunks between its commas. -/
theorem andSplit_andWords : ∀ (xs : List Words) (x : Words), (∀ n ∈ x :: xs, n.contains "and" = false) →
    andSplit (andWords xs x) = some (xs, x)
  | [], x, h => by simp [andWords, andSplit, breakAnd_none x (h x (by simp))]
  | [y], x, h => by simp [andWords, andSplit, breakAnd_split y x (h y (by simp))]
  | y :: z :: rest, x, h => by
    obtain ⟨w, ws', e⟩ := andWords_cons (z :: rest) x
    have ih := andSplit_andWords (z :: rest) x (fun n hn => h n (by
      simp only [List.mem_cons] at hn ⊢
      rcases hn with hn | hn | hn
      · exact Or.inl hn
      · exact Or.inr (Or.inr (Or.inl hn))
      · exact Or.inr (Or.inr (Or.inr hn))))
    simp only [andWords]
    rw [e, andSplit, ← e, ih]
    rfl

theorem sepBy_cons_cons (sep : Tok) (c d : List Tok) (ds : List (List Tok)) :
    sepBy sep (c :: d :: ds) = c ++ sep :: sepBy sep (d :: ds) := by
  simp [sepBy]

/-- A For-each sentence after its opening phrase: its first noun's words, then a comma, and after it no "at most one of
the following holds" or the rest. -/
theorem forEach_tail (xs : List Words) (x : Words) (a : Atom) :
    ∃ w0 rest, sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a]) = ws w0 ++ .kw .comma :: rest ∧
      ∀ h, .kw (.holds h) ∉ rest := by
  obtain ⟨w0, ws', e⟩ := andWords_cons xs x
  obtain ⟨d, ds, hd⟩ : ∃ d ds, ws'.map ws ++ [atomToks a] = d :: ds :=
    List.exists_cons_of_ne_nil (by simp)
  refine ⟨w0, sepBy (.kw .comma) (d :: ds), by rw [e, List.map_cons, List.cons_append, hd, sepBy_cons_cons], ?_⟩
  intro h hm
  have hany : (sepBy (.kw .comma) (d :: ds)).any (· == .kw (.holds h)) = true :=
    List.any_eq_true.mpr ⟨_, hm, by simp⟩
  rw [any_sepBy _ _ (by simp), ← hd, List.any_append, List.any_map] at hany
  simp only [Function.comp_def, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at hany
  rcases hany with ⟨w, _, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact ws_no_kw w _ ht
  · simpa [atomTok] using atomToks_all a _ ht

/-- A For-each sentence's tokens after "For each" open no choice: its first noun's comma is followed by no "at most
one of the following holds" or the rest. -/
theorem choiceOpens_forEach (w0 : Words) (rest : List Tok) (hr : ∀ h, .kw (.holds h) ∉ rest) :
    choiceOpens (ws w0 ++ .kw .comma :: rest) = false := by
  simp only [choiceOpens, breakKw_ws]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t with
    | kw k => cases k <;> first | rfl | exact absurd List.mem_cons_self (hr _)
    | _ => rfl

theorem atomToks_no_comma (a : Atom) : .kw .comma ∉ atomToks a := fun h => by
  have := atomToks_all a _ h
  simp [atomTok] at this

theorem parseForEach_verbalize (xs : List Words) (x : Words) (a : Atom)
    (hn : ∀ n ∈ x :: xs, n.contains "and" = false) (ha : atomOK S a = true) :
    parseForEach S (sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a])) = some (.forEach xs x a) := by
  obtain ⟨w0, ws', e⟩ := andWords_cons xs x
  have hs : (splitTok (.kw .comma) (sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a]))).1 ::
      (splitTok (.kw .comma) (sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a]))).2 =
        (andWords xs x).map ws ++ [atomToks a] := by
    rw [e, List.map_cons, List.cons_append, splitTok_sepBy]
    intro y hy
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | ⟨w, _, rfl⟩ | rfl
    · exact ws_no_kw _ _
    · exact ws_no_kw _ _
    · exact atomToks_no_comma a
  simp only [parseForEach, hs, List.getLast?_concat, List.dropLast_concat, allWords_map, andSplit_andWords xs x hn,
    parseAtom_atomToks S a ha, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem orKw_not_atomToks (a : Atom) : .kw .orKw ∉ atomToks a := fun h => atomTok_ne (atomToks_all a _ h) .orKw rfl rfl

theorem restToks_all (a : Atom) : ∀ x ∈ restToks a, atomTok x = true := by
  intro x hx
  simp only [restToks, List.mem_append, List.mem_flatMap] at hx
  rcases hx with ⟨p, _, h⟩ | h
  · exact midToks_all _ _ x h
  · exact ws_all _ x h

/-- An atom whose first role is said bare, with no subscript or value, is said as its first noun, then the rest. -/
theorem atomToks_lead (a : Atom) (h : a.ts.headD {} = {}) : atomToks a = ws a.r.head ++ restToks a := by
  simp only [atomToks, restToks, h]
  rfl

theorem disjRest_mapM (x : Words) (as : List Atom) (ha : ∀ a ∈ as, atomOK S a = true)
    (hx : ∀ a ∈ as, a.r.head = x ∧ a.ts.headD {} = {}) :
    (as.map restToks).mapM (fun c => parseAtom S (ws x ++ c)) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h1 : parseAtom S (ws x ++ restToks a) = some a := by
      rw [← (hx a List.mem_cons_self).1, ← atomToks_lead a (hx a List.mem_cons_self).2]
      exact parseAtom_atomToks S a (ha a List.mem_cons_self)
    simp [h1, ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (fun b hb => hx b (List.mem_cons_of_mem _ hb))]

theorem atoms_mapM (as : List Atom) (ha : ∀ a ∈ as, atomOK S a = true) :
    (as.map atomToks).mapM (parseAtom S) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [parseAtom_atomToks S a (ha a List.mem_cons_self), ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))]

theorem atoms_comp (as : List Atom) (h : ∀ a ∈ as, atomOK S a = true) :
    as.mapM (parseAtom S ∘ atomToks) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [parseAtom_atomToks S a (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

/-- A mandatory's clauses said after its noun, "or" between each two, each saying its noun's role first and each other
role "some", parse back to it. -/
theorem parseDisjEach_sepBy (x : Words) (a0 : Atom) (rest : List Atom) (ha : ∀ a ∈ a0 :: rest, atomOK S a = true)
    (hx : ∀ a ∈ a0 :: rest, a.r.head = x ∧ a.ts.headD {} = {}) (hs : ∀ a ∈ a0 :: rest, someRest 0 a = true) :
    parseDisjEach S (ws x ++ sepBy (.kw .orKw) ((a0 :: rest).map restToks)) = some (.disj true x (a0 :: rest)) := by
  have e : ws x ++ sepBy (.kw .orKw) ((a0 :: rest).map restToks) =
      sepBy (.kw .orKw) ((ws x ++ restToks a0) :: rest.map restToks) := by
    simp [sepBy, List.append_assoc]
  have hsp : splitTok (.kw .orKw) (ws x ++ sepBy (.kw .orKw) ((a0 :: rest).map restToks)) =
      (ws x ++ restToks a0, rest.map restToks) := by
    rw [e]
    apply splitTok_sepBy
    intro y hy hm
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨a, _, rfl⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact ws_no_kw x _ hm
      · exact atomTok_ne (restToks_all a0 _ hm) .orKw rfl rfl
    · exact atomTok_ne (restToks_all a _ hm) .orKw rfl rfl
  have h0 : parseAtom S (ws x ++ restToks a0) = some a0 := by
    rw [← (hx a0 List.mem_cons_self).1, ← atomToks_lead a0 (hx a0 List.mem_cons_self).2]
    exact parseAtom_atomToks S a0 (ha a0 List.mem_cons_self)
  have hr := disjRest_mapM S x rest (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    (fun b hb => hx b (List.mem_cons_of_mem _ hb))
  have hall : (a0 :: rest).all (someRest 0) = true := List.all_eq_true.mpr hs
  simp only [parseDisjEach, hsp, h0, Option.bind_eq_bind, Option.bind_some, (hx a0 List.mem_cons_self).1, hr, hall,
    ↓reduceIte]
  rfl

/-- A disjunctive mandatory said "Each", its noun said once, parses back to itself. -/
theorem parseDisjEach_verbalize (x : Words) (as : List Atom) (h2 : 2 ≤ as.length)
    (ha : ∀ a ∈ as, atomOK S a = true) (hx : ∀ a ∈ as, a.r.head = x ∧ a.ts.headD {} = {})
    (hs : ∀ a ∈ as, someRest 0 a = true) :
    parseCore S (verbalize (.disj true x as)) = some (.disj true x as) := by
  obtain ⟨a0, a1, rest, rfl⟩ := two_le h2
  have hor : Tok.kw .orKw ∈ ws x ++ sepBy (.kw .orKw) ((a0 :: a1 :: rest).map restToks) := by
    simp [sepBy]
  simp only [verbalize, parseCore, hor, ↓reduceIte]
  exact parseDisjEach_sepBy S x a0 (a1 :: rest) ha hx hs

/-- A mandatory said of one role after "Each" parses back to itself where the quantified family does not read it. -/
theorem parseDisjEach_one (x : Words) (a : Atom) (ha : atomOK S a = true) (hx : a.r.head = x ∧ a.ts.headD {} = {})
    (hs : someRest 0 a = true) (hq : parseEach S (ws x ++ restToks a) = none) :
    parseCore S (verbalize (.disj true x [a])) = some (.disj true x [a]) := by
  have hno : Tok.kw .orKw ∉ ws x ++ restToks a := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ws_no_kw x _ hm
    · exact atomTok_ne (restToks_all a _ hm) .orKw rfl rfl
  have e : ws x ++ sepBy (.kw .orKw) ([a].map restToks) = ws x ++ restToks a := by simp [sepBy]
  have h1 := parseDisjEach_sepBy S x a [] (by simpa using ha) (by simpa using hx) (by simpa using hs)
  rw [e] at h1
  simp only [verbalize, e, parseCore, hno, ↓reduceIte, hq]
  exact h1

/-- A disjunctive mandatory said "For each" parses back to itself. -/
theorem parseDisjFor_verbalize (x : Words) (as : List Atom) (h2 : 2 ≤ as.length)
    (ha : ∀ a ∈ as, atomOK S a = true) :
    parseCore S (verbalize (.disj false x as)) = some (.disj false x as) := by
  obtain ⟨a0, a1, rest, rfl⟩ := two_le h2
  have hr : ∀ h, Tok.kw (.holds h) ∉ sepBy (.kw .orKw) ((a0 :: a1 :: rest).map atomToks) := by
    intro h hm
    rcases sepBy_mem hm with e | ⟨c, hc, hm⟩
    · cases e
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      exact atomTok_ne (atomToks_all a _ hm) (.holds h) rfl rfl
  have hor : Tok.kw .orKw ∈ ws x ++ .kw .comma :: sepBy (.kw .orKw) ((a0 :: a1 :: rest).map atomToks) := by
    simp [sepBy]
  have hs : splitTok (.kw .orKw) (sepBy (.kw .orKw) ((a0 :: a1 :: rest).map atomToks)) =
      (atomToks a0, (a1 :: rest).map atomToks) := by
    apply splitTok_sepBy
    intro y hy
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨a, _, rfl⟩ <;> exact orKw_not_atomToks _
  have hm := atoms_mapM S (a0 :: a1 :: rest) ha
  simp only [List.map_cons] at hm
  simp only [verbalize, parseCore, choiceOpens_forEach x _ hr, Bool.false_eq_true, ↓reduceIte, hor, parseDisjFor,
    breakKw_ws, words_ws, Option.bind_eq_bind, Option.bind_some]
  rw [hs]
  simp only [List.map_cons, hm, Option.bind_some]
  rfl

/-! ### A conjunction of facts, and a choice over roles

Halpin and Curland's negative verbalization of a join, "It is impossible that" and its facts, "and" between each two,
and the prohibition of a fact, "It is forbidden that" and the same, parse back to themselves where no reading of the
facts says the word "and"; and a choice whose clauses are facts of fact types the For-each nouns play roles of parses
back to itself, its clauses not being the clauses of a choice over unary readings. A sentence that says a constraint
says some token no fact says, so it is never read as facts said together. -/

theorem words_none_of_kw {ts : List Tok} {k : Kw} (h : .kw k ∈ ts) : words? ts = none := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · rfl
    · cases t with
      | word w => simp [words?, ih hm]
      | _ => rfl

/-- Clauses one of which says a keyword after its first token are no clauses "that x c". -/
theorem clauses_none (x : Words) :
    ∀ (cs : List (List Tok)), (∃ c ∈ cs, ∃ k, .kw k ∈ c.tail) → clauses x cs = none
  | [], ⟨_, hc, _⟩ => by simp at hc
  | c :: cs, ⟨c', hc', k, hk⟩ => by
    rcases List.mem_cons.mp hc' with rfl | hc'
    · cases c' with
      | nil => simp [clauses]
      | cons t rest =>
        by_cases ht : t = .kw .that
        · subst ht
          have hk' : .kw k ∈ rest := hk
          simp [clauses, words_none_of_kw hk']
        · cases t with
          | kw k' => cases k' <;> simp_all [clauses]
          | _ => simp [clauses]
    · have ih := clauses_none x cs ⟨c', hc', k, hk⟩
      simp [clauses, ih]

theorem mem_tail_append {p q : List α} {x : α} (hp : p ≠ []) (hx : x ∈ q) : x ∈ (p ++ q).tail := by
  cases p with
  | nil => exact absurd rfl hp
  | cons y ys => simp [hx]

/-- A clause of a choice over roles that says two roles or more says a keyword after its first token: the "that" or
"some" before its second role's noun. -/
theorem choiceAtom_kw (ns : List Words) (a : Atom) (ha : atomOK S a = true) (h2 : 2 ≤ a.ts.length)
    (hc : choiceAtom ns a = true) : ∃ k, .kw k ∈ (atomToks a).tail := by
  obtain ⟨r, ts⟩ := a
  simp only [atomOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at ha
  obtain ⟨⟨⟨_, hl⟩, hh⟩, _⟩ := ha
  obtain ⟨t0, t1, tr, rfl⟩ : ∃ t0 t1 tr, ts = t0 :: t1 :: tr := by
    match ts, h2 with
    | t0 :: t1 :: tr, _ => exact ⟨t0, t1, tr, rfl⟩
  obtain ⟨m0, mr, hm⟩ : ∃ m0 mr, r.mids = m0 :: mr := by
    cases e : r.mids with
    | nil => simp [e] at hl
    | cons m0 mr => exact ⟨m0, mr, rfl⟩
  simp only [choiceAtom, Bool.and_eq_true, List.all_eq_true] at hc
  have hq := hc.1 t1 (by simp)
  simp only [Bool.or_eq_true, beq_iff_eq] at hq
  have hne : qToks t0.q ++ ws r.head ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_append, ws, List.length_map, List.length_nil] at this
    exact hh (List.eq_nil_of_length_eq_zero (by omega))
  rcases hq.2 with hq | hq
  · refine ⟨.that, ?_⟩
    simp only [atomToks, List.headD_cons, List.tail_cons, hm, List.zip_cons_cons, List.flatMap_cons]
    rw [← List.append_assoc]
    apply mem_tail_append hne
    simp [midToks, qToks, hq]
  · refine ⟨.someKw, ?_⟩
    simp only [atomToks, List.headD_cons, List.tail_cons, hm, List.zip_cons_cons, List.flatMap_cons]
    rw [← List.append_assoc]
    apply mem_tail_append hne
    simp [midToks, qToks, hq]

theorem parseConj_sepBy (as : List Atom) (hne : as ≠ []) (ha : ∀ a ∈ as, atomOK S a = true)
    (hand : ∀ a ∈ as, (atomToks a).contains (.word "and") = false) :
    parseConj S (sepBy (.word "and") (as.map atomToks)) = some as := by
  obtain ⟨a0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hs : splitTok (.word "and") (sepBy (.word "and") ((a0 :: rest).map atomToks)) =
      (atomToks a0, rest.map atomToks) := by
    rw [List.map_cons]
    apply splitTok_sepBy
    intro y hy
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨a, hm, rfl⟩
    · simpa using hand a0 (by simp)
    · simpa using hand a (by simp [hm])
  have hm := atoms_mapM S (a0 :: rest) ha
  simp only [List.map_cons] at hm
  simp only [parseConj, hs, hm]

theorem parseAtom_toks {ts : List Tok} {a : Atom} (h : parseAtom S ts = some a) : ts = atomToks a := by
  unfold parseAtom at h
  cases hr : readingB S (wordsOf ts) with
  | none => simp [hr] at h
  | some r =>
    cases hb : termsOf r ts with
    | none => simp [hr, hb] at h
    | some bs =>
      simp [hr, hb] at h
      obtain ⟨he, rfl⟩ := h
      exact he.symm

/-- Tokens that hold a keyword no atom says are no atom. -/
theorem parseAtom_none_of_kw {ts : List Tok} {k : Kw} (hk : atomTok (.kw k) = false) (h : .kw k ∈ ts) :
    parseAtom S ts = none := by
  cases e : parseAtom S ts with
  | none => rfl
  | some a =>
    rw [parseAtom_toks S e] at h
    exact absurd rfl (atomTok_ne (atomToks_all a _ h) k hk)

theorem splitTok_mem (sep : Tok) : ∀ (ts : List Tok) (t : Tok), t ∈ ts →
    t = sep ∨ t ∈ (splitTok sep ts).1 ∨ ∃ c ∈ (splitTok sep ts).2, t ∈ c
  | [], _, h => by simp at h
  | x :: xs, t, h => by
    have ih := splitTok_mem sep xs
    simp only [splitTok]
    split
    · next hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hx
      · rcases ih t h with e | m | ⟨c, hc, m⟩
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, m⟩)
        · exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem _ hc, m⟩)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases ih t h with e | m | ⟨c, hc, m⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ m))
        · exact Or.inr (Or.inr ⟨c, hc, m⟩)

theorem mapM_some {f : α → Option β} : ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact mapM_some l bs hl x hx

/-- Facts said together are said in an atom's tokens and the word "and" alone. -/
theorem parseConj_atomTok {ts : List Tok} {as : List Atom} (h : parseConj S ts = some as) :
    ∀ t ∈ ts, atomTok t = true := by
  intro t ht
  unfold parseConj at h
  rcases splitTok_mem (.word "and") ts t ht with rfl | m | ⟨c, hc, m⟩
  · rfl
  · obtain ⟨a, ha⟩ := mapM_some _ _ h _ List.mem_cons_self
    rw [parseAtom_toks S ha] at m
    exact atomToks_all a t m
  · obtain ⟨a, ha⟩ := mapM_some _ _ h _ (List.mem_cons_of_mem _ hc)
    rw [parseAtom_toks S ha] at m
    exact atomToks_all a t m

/-- A constraint's sentence says a token no fact says. -/
theorem verbalize_nonAtom (o : Obj) (hc : isConstraint o = true) : ∃ t ∈ verbalize o, atomTok t = false := by
  cases o with
  | exclusiveSubtypes => exact ⟨.kw .lbrace, by simp [verbalize], rfl⟩
  | values => exact ⟨.kw .possibleValuesOf, by simp [verbalize], rfl⟩
  | quantified => exact ⟨.kw .each, by simp [verbalize], rfl⟩
  | combination => exact ⟨.kw .each, by simp [verbalize], rfl⟩
  | ring k r => exact ⟨.kw (.ring k), by simp [verbalize], rfl⟩
  | choice => exact ⟨.kw .forEach, by simp [verbalize], rfl⟩
  | forEach => exact ⟨.kw .forEach, by simp [verbalize], rfl⟩
  | choiceOf => exact ⟨.kw .forEach, by simp [verbalize], rfl⟩
  | disj b x as =>
    cases b
    · exact ⟨.kw .forEach, by simp [verbalize], rfl⟩
    · exact ⟨.kw .each, by simp [verbalize], rfl⟩
  | rule i => exact ⟨.kw (if i then .iff else .ifKw), by simp [verbalize], by cases i <;> rfl⟩
  | drule i => exact ⟨.kw (if i then .iff else .ifKw), by simp [verbalize], by cases i <;> rfl⟩
  | jrule i => exact ⟨.kw (if i then .iff else .ifKw), by simp [verbalize], by cases i <;> rfl⟩
  | _ => simp [isConstraint] at hc

/-- A constraint said after "It is forbidden that" is not read as facts said together. -/
theorem parseConj_constraint (o : Obj) (hc : isConstraint o = true) : parseConj S (verbalize o) = none := by
  cases h : parseConj S (verbalize o) with
  | none => rfl
  | some as =>
    obtain ⟨t, ht, hf⟩ := verbalize_nonAtom o hc
    have := parseConj_atomTok S h t ht
    rw [hf] at this
    cases this

/-- A choice over roles parses back to itself. -/
theorem parseChoiceOf_verbalize (hk : Holds) (xs : List Words) (x : Words) (as : List Atom)
    (h : wf S (.choiceOf hk xs x as) = true) :
    parseCore S (verbalize (.choiceOf hk xs x as)) = some (.choiceOf hk xs x as) := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hxs, hn⟩, h2⟩, ha⟩, ⟨a2, ha2, hl2⟩⟩, hc⟩ := h
  have hn' : ∀ n ∈ x :: xs, n.contains "and" = false := fun n hm => by
    have := hn n hm
    simp only [Bool.not_eq_true'] at this
    exact this.2
  obtain ⟨c, hcw⟩ : ∃ c, andWords xs x = [c] := by
    match xs, hxs with
    | [], _ => exact ⟨x, rfl⟩
    | [y], _ => exact ⟨y ++ "and" :: x, rfl⟩
    | _ :: _ :: _, h => exact absurd h (by simp)
  have hsplit : andSplit [c] = some (xs, x) := hcw ▸ andSplit_andWords xs x hn'
  obtain ⟨a0, a1, rest, rfl⟩ := two_le h2
  have hsemi : splitTok (.kw .semi) (sepBy (.kw .semi) ((a0 :: a1 :: rest).map atomToks)) =
      (atomToks a0, (a1 :: rest).map atomToks) := by
    rw [List.map_cons]
    apply splitTok_sepBy
    intro y hy
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨a, _, rfl⟩ <;> exact fun hm => atomTok_ne (atomToks_all _ _ hm) .semi rfl rfl
  have hm : (atomToks a0 :: (a1 :: rest).map atomToks).mapM (parseAtom S) = some (a0 :: a1 :: rest) :=
    atoms_mapM S (a0 :: a1 :: rest) ha
  have hnone : clauses c (atomToks a0 :: (a1 :: rest).map atomToks) = none := by
    apply clauses_none c
    obtain ⟨k, hk⟩ := choiceAtom_kw S _ a2 (ha a2 ha2) hl2 (hc a2 ha2)
    refine ⟨atomToks a2, ?_, k, hk⟩
    rcases List.mem_cons.mp ha2 with rfl | ha2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha2)
  have hv : verbalize (.choiceOf hk xs x (a0 :: a1 :: rest)) = .kw .forEach :: (ws c ++ .kw .comma ::
      .kw (.holds hk) :: sepBy (.kw .semi) ((a0 :: a1 :: rest).map atomToks)) := by
    simp [verbalize, hcw, sepBy]
  rw [hv]
  simp only [parseCore, choiceOpens, breakKw_ws, ↓reduceIte, parseChoice, words_ws, Option.bind_eq_bind,
    Option.bind_some, hsemi, hnone, Option.bind_none, Option.orElse, parseChoiceOf, hsplit, hm]
  rfl

/-- A possibility's clause parses back to itself. -/
theorem parseClause_clauseToks (c : Option (Words × Option Nat) × Atom) (h : atomOK S c.2 = true) :
    parseClause S (clauseToks c) = some c := by
  obtain ⟨b, a⟩ := c
  cases b with
  | some b =>
    simp [clauseToks, parseClause, breakKw_noKw _ _ _ (nameToks_noKw b), nameOf_nameToks, parseAtom_atomToks S a h]
  | none =>
    simp only [clauseToks]
    unfold parseClause
    split
    · rename_i rest e
      have hmem : Tok.kw .forSome ∈ atomToks a := e ▸ List.mem_cons_self
      exact absurd rfl (atomTok_ne (atomToks_all a _ hmem) .forSome (by decide))
    · simp [parseAtom_atomToks S a h]

/-- A possibility parses back to itself. -/
theorem parsePossible_verbalize (cs : List (Option (Words × Option Nat) × Atom)) (hne : cs ≠ [])
    (ha : ∀ c ∈ cs, atomOK S c.2 = true) (hand : ∀ c ∈ cs, (clauseToks c).contains (.word "and") = false) :
    parsePossible S (sepBy (.word "and") (possClauses cs)) = some (.possible cs) := by
  obtain ⟨c0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hs : splitTok (.word "and") (sepBy (.word "and") (possClauses (c0 :: rest))) =
      (clauseToks c0, rest.map fun c => .kw .that :: clauseToks c) := by
    simp only [possClauses]
    apply splitTok_sepBy
    intro y hy
    simp only [List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨c, hm, rfl⟩
    · simpa using hand c0 (by simp)
    · simpa using hand c (by simp [hm])
  have hr : ∀ l : List (Option (Words × Option Nat) × Atom), (∀ c ∈ l, atomOK S c.2 = true) →
      (l.map fun c => Tok.kw .that :: clauseToks c).mapM (thatClause S) = some l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.mapM_cons, thatClause, parseClause_clauseToks S c (hl c (by simp)),
        ih (fun d hd => hl d (by simp [hd]))]
      rfl
  simp only [parsePossible, hs, parseClause_clauseToks S c0 (ha c0 (by simp)),
    hr rest (fun d hd => ha d (by simp [hd]))]
  rfl

theorem parseCore_verbalize (o : Obj) (hc : ∀ d o', o ≠ .deontic d o')
    (hi : ∀ as, o ≠ .impossible true as) (h : wf S o = true) :
    parseCore S (verbalize o) = some o := by
  cases o with
  | entityType n m =>
    by_cases hm : m = ""
    · subst hm
      have hr : refToks "" = [] := by simp [refToks]
      have hd : isDRule (verbalize (.entityType n "")) = false :=
        isDRule_of_noBind (by simp [verbalize, hr, ws, List.any_append, bindTok])
      simp only [verbalize, hr, List.nil_append] at hd ⊢
      rw [parseCore_decl S (opens_ws n _ rfl) hd, parseDecl, breakKw_ws]
      simp [entityPre_ws_nil]
    · have hr : refToks m = [.ref m] := by simp [refToks, hm]
      have hd : isDRule (verbalize (.entityType n m)) = false :=
        isDRule_of_noBind (by simp [verbalize, hr, ws, List.any_append, bindTok])
      simp only [verbalize, hr, List.cons_append, List.nil_append] at hd ⊢
      rw [parseCore_decl S (opens_ws n _ rfl) hd, parseDecl, breakKw_ws_ref]
      simp [entityPre_ws]
  | valueType n =>
    have hd : isDRule (verbalize (.valueType n)) = false :=
      isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
    simp only [verbalize] at hd ⊢
    rw [parseCore_decl S (opens_ws n _ rfl) hd, parseDecl, breakKw_ws]
    simp [words_ws]
  | subtype a b =>
    have hd : isDRule (verbalize (.subtype a b)) = false :=
      isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
    simp only [verbalize] at hd ⊢
    rw [parseCore_decl S (opens_ws a _ rfl) hd, parseDecl, breakKw_ws]
    simp [words_ws]
  | objectifies n r =>
    simp only [wf, Bool.and_eq_true] at h
    have hd : isDRule (verbalize (.objectifies n r)) = false :=
      isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
    simp only [verbalize] at hd ⊢
    rw [parseCore_decl S (opens_ws n _ rfl) hd, parseDecl, breakKw_ws]
    simp [words_ws, readingB_words S r h.2]
  | exclusiveSubtypes subs sup =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨s0, s1, ss, rfl⟩ := two_le h.1.1
    simp only [verbalize, parseCore, parseExclusive]
    rw [breakAt_append _ _ _ (kw_not_mem_sepBy_ws .rbrace .comma (by decide) _)]
    have hs := splitTok_sepBy (.kw .comma) (ws s0) ((s1 :: ss).map ws)
      (by simpa using no_kw_chunks .comma (s0 :: s1 :: ss))
    have := allWords_map (s0 :: s1 :: ss)
    simp only [List.map_cons] at hs this ⊢
    simp [hs, this, words_ws]
  | values n vs =>
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    simp only [verbalize, parseCore, parseValues, breakKw_ws]
    simp [words_ws, litsC_litList h.2]
  | fact r vs =>
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at h
    have hd : isDRule (verbalize (.fact r vs)) = false :=
      isDRule_of_noConn (any_conn_nokw _ (factToks_nokw r vs))
    simp only [verbalize] at hd ⊢
    rw [parseCore_decl S (opens_factToks r vs) hd, parseDecl, breakKw_nokw _ (factToks_nokw r vs)]
    have hw : words? (factToks r vs) = none := words?_lit _ _ _
    simp [hw, parseFact, wordsOf_factToks r vs h.2, litsOf_factToks r vs h.2, readingB_words S r h.1]
  | factType r d =>
    simp only [wf] at h
    cases d with
    | true =>
      have hd : isDRule (verbalize (.factType r true)) = false :=
        isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
      simp only [verbalize, ite_true] at hd ⊢
      rw [parseCore_decl S (opens_ws _ _ rfl) hd, parseDecl, breakKw_ws]
      simp [words_ws, readingB_words S r h]
    | false =>
      have hd : isDRule (verbalize (.factType r false)) = false :=
        isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
      simp only [verbalize, Bool.false_eq_true, ite_false, List.append_nil] at hd ⊢
      rw [parseCore_decl S (by simpa using opens_ws r.words [] rfl) hd, parseDecl, breakKw_ws_nil]
      simp [words_ws, readingB_words S r h]
  | readings r as d =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hr, hne⟩, has⟩ := h
    obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, as = a0 :: rest := by
      cases as with
      | nil => exact absurd rfl hne
      | cons a0 rest => exact ⟨a0, rest, rfl⟩
    have e : verbalize (.readings r (a0 :: rest) d) = ws r.words ++ .kw .slash ::
        (sepBy (.kw .slash) ((a0 :: rest).map fun x => ws x.words) ++ (if d then [.kw .derived] else [])) := by
      simp [verbalize, sepBy, List.append_assoc]
    have hd : isDRule (verbalize (.readings r (a0 :: rest) d)) = false := by
      apply isDRule_of_noBind
      rw [e]
      cases d <;> simp [ws, bindTok, sepBy, List.any_append, List.any_flatMap]
    rw [e] at hd ⊢
    rw [parseCore_decl S (opens_ws _ _ rfl) hd, parseDecl, breakKw_ws]
    exact parseAlts_verbalize S r a0 rest d hr has
  | quantified q a p adj b t =>
    simp only [wf, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hap, _⟩, hbt⟩, hnh⟩, hadj⟩ := h
    have hs : S.textSplit (adj ++ (b ++ t)) = (adj, b ++ t) := by
      rcases hadj with he | ht
      · rw [List.isEmpty_iff.mp he]
        exact S.pair_text b t hbt
      · exact S.text_split adj _ ht
    have hno : Tok.kw .orKw ∉ ws (a ++ p) ++ .kw (.quant q) :: ws (adj ++ b ++ t) := by simp [ws]
    simp only [verbalize, parseCore, hno, ↓reduceIte, parseEach, breakKw_ws]
    simp [words_ws, List.append_assoc, S.pair_split a p hap, hs, S.pair_split b t hbt, unhyph_bare adj hnh]
  | combination ns r =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlen, _⟩, hr⟩ := h
    obtain ⟨n0, n1, rest, rfl⟩ := two_le hlen
    have e : sepBy (.kw .comma) ((n0 :: n1 :: rest).map ws) ++ .kw .combination :: ws r.words =
        ws n0 ++ .kw .comma :: (sepBy (.kw .comma) ((n1 :: rest).map ws) ++ .kw .combination :: ws r.words) := by
      simp [sepBy, List.append_assoc]
    have hb := breakKw_ws n0 (sepBy (.kw .comma) ((n1 :: rest).map ws) ++ .kw .combination :: ws r.words) .comma
    rw [← e] at hb
    have hno : Tok.kw .orKw ∉ sepBy (.kw .comma) ((n0 :: n1 :: rest).map ws) ++ .kw .combination :: ws r.words := by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨kw_not_mem_sepBy_ws .orKw .comma (by decide) _, by decide, ws_no_kw _ _⟩
    simp only [verbalize, parseCore, hno, ↓reduceIte, parseEach, hb]
    rw [breakAt_append _ _ _ (kw_not_mem_sepBy_ws .combination .comma (by decide) _)]
    have hs := splitTok_sepBy (.kw .comma) (ws n0) ((n1 :: rest).map ws)
      (by simpa using no_kw_chunks .comma (n0 :: n1 :: rest))
    have := allWords_map (n0 :: n1 :: rest)
    simp only [List.map_cons] at hs this ⊢
    simp [hs, this, words_ws, readingB_words S r hr]
  | ring k r =>
    simp only [wf] at h
    have hd : isDRule (verbalize (.ring k r)) = false :=
      isDRule_of_noBind (by simp [verbalize, ws, List.any_append, bindTok])
    simp only [verbalize] at hd ⊢
    rw [parseCore_decl S (opens_ws _ _ rfl) hd, parseDecl, breakKw_ws]
    simp [words_ws, readingB_words S r h]
  | forEach xs x a =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hn, ha⟩, -⟩ := h
    have hn' : ∀ n ∈ x :: xs, n.contains "and" = false := fun n hm => by
      have := hn n hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.2
    obtain ⟨w0, rest, e, hr⟩ := forEach_tail xs x a
    have hno : Tok.kw .orKw ∉ sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a]) := by
      intro hm
      rcases sepBy_mem hm with e' | ⟨c, hc, hm⟩
      · cases e'
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
        rcases hc with ⟨w, _, rfl⟩ | rfl
        · exact ws_no_kw w _ hm
        · exact orKw_not_atomToks a hm
    have hif : Tok.kw .ifKw ∉ sepBy (.kw .comma) ((andWords xs x).map ws ++ [atomToks a]) := by
      intro hm
      rcases sepBy_mem hm with e' | ⟨c, hc, hm⟩
      · cases e'
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hc
        rcases hc with ⟨w, _, rfl⟩ | rfl
        · exact ws_no_kw w _ hm
        · exact atomTok_ne (atomToks_all a _ hm) .ifKw (by decide) rfl
    simp only [verbalize, parseCore]
    rw [e, choiceOpens_forEach w0 rest hr, ← e]
    simp only [Bool.false_eq_true, hno, hif, ↓reduceIte]
    exact parseForEach_verbalize S xs x a hn' ha
  | disj b x as =>
    cases b with
    | true =>
      simp only [wf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        Bool.true_and, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨hn, ha⟩, -⟩, hall⟩ := h
      have hx : ∀ a ∈ as, a.r.head = x ∧ a.ts.headD {} = {} := fun a hm => by
        have := (hall a hm).2
        simpa using this
      have hs : ∀ a ∈ as, someRest 0 a = true := fun a hm => by
        have := (hall a hm).1
        simpa [disjRole] using this
      rcases hn with h2 | ⟨h1, hq⟩
      · exact parseDisjEach_verbalize S x as h2 ha hx hs
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        exact parseDisjEach_one S x a (ha a (by simp)) (hx a (by simp)) (hs a (by simp)) (by simpa using hq)
    | false =>
      simp only [wf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.false_and,
        Bool.false_eq_true, or_false] at h
      exact parseDisjFor_verbalize S x as h.1.1.1 h.1.1.2
  | choice hk x cs =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c0, c1, cs', rfl⟩ := two_le h.1.2
    simp only [verbalize, parseCore, choiceOpens, parseChoice, breakKw_ws, ↓reduceIte]
    have hs := splitTok_sepBy (.kw .semi) (clause x c0) ((c1 :: cs').map (clause x))
      (by simpa using no_semi_clauses x (c0 :: c1 :: cs'))
    have := clauses_map x (c0 :: c1 :: cs')
    simp only [List.map_cons] at hs this ⊢
    simp [hs, words_ws, this]
  | rule i c as =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hc', hne⟩, hall⟩ := h
    obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, as = a0 :: rest := by
      cases as with
      | nil => simp at hne
      | cons a0 rest => exact ⟨a0, rest, rfl⟩
    have hs := splitTok_sepBy (.kw .andKw) (ante a0) (rest.map ante) (by simpa using no_and_antes (a0 :: rest))
    have ha := antes_map S (a0 :: rest) hall
    simp only [List.map_cons] at ha
    have hd : isDRule (verbalize (.rule i c (a0 :: rest))) = false := by
      apply isDRule_of_noBind
      have ha : ∀ a : Bool × BReading, (ante a).any bindTok = false := by
        intro a; obtain ⟨n, x⟩ := a; cases n <;> simp [ante, ws, bindTok, List.any_append]
      cases i <;> simp [verbalize, List.any_append, any_sepBy bindTok (.kw .andKw) rfl, ws, bindTok, ha]
    simp only [verbalize, List.map_cons] at hd ⊢
    rw [parseCore_decl S (opens_ws _ _ (by cases i <;> rfl)) hd, parseDecl, breakKw_ws]
    cases i <;> simp [parseRule, wordAnd_ws, words_ws, readingB_words S c hc', hs, ha]
  | deontic d o' => exact absurd rfl (hc d o')
  | impossible d as =>
    cases d with
    | true => exact absurd rfl (hi as)
    | false =>
      simp only [wf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hne, ha⟩, -⟩, hand⟩, -⟩ := h
      simp only [verbalize, Bool.false_eq_true, ↓reduceIte, parseCore, parseConj_sepBy S as hne ha hand]
      rfl
  | choiceOf hk xs x as => exact parseChoiceOf_verbalize S hk xs x as h
  | dataType n t =>
    have e : ws n ++ [.word "is", .word t] = ws (n ++ ["is", t]) := by simp [ws]
    simp only [verbalize, parseCore, parseDataType, e, words_ws]
    simp
  | possible cs =>
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hne, ha⟩, -⟩, hand⟩, -⟩, -⟩ := h
    simp only [verbalize, parseCore]
    exact parsePossible_verbalize S cs hne ha hand
  | drule i c as =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨hc', hne⟩, hall⟩, hb⟩, hcq⟩, hant⟩ := h
    obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, as = a0 :: rest := by
      cases as with
      | nil => exact absurd rfl hne
      | cons a0 rest => exact ⟨a0, rest, rfl⟩
    have hhd : c.r.head ≠ [] := by
      simp only [atomOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc'
      exact hc'.1.2
    have hop : opens (verbalize (.drule i c (a0 :: rest))) = false := by
      obtain ⟨h0, hs, hh⟩ : ∃ h0 hs, c.r.head = h0 :: hs := by
        cases e : c.r.head with
        | nil => exact absurd e hhd
        | cons h0 hs => exact ⟨h0, hs, rfl⟩
      have hq := headQ_of_unquantified hcq
      simp only [verbalize, atomToks]
      rw [hh]
      generalize (c.ts.headD {}).q = q at hq
      cases q <;> first | rfl | exact absurd rfl hq
    have hdb : ∀ a : Bool × Atom, (danteToks a).any bindTok = (atomToks a.2).any bindTok := by
      intro a; obtain ⟨n, x⟩ := a; simp only [danteToks, List.any_append]; split <;> simp [bindTok]
    have hbind : (verbalize (.drule i c (a0 :: rest))).any bindTok = true := by
      simp only [verbalize, List.any_append, List.any_cons, any_sepBy bindTok (.kw .andKw) rfl, List.map_cons,
        List.any_map, Function.comp_def, hdb]
      rcases hb with hb | hb <;> cases i <;> simp_all [bindTok]
    have hconn : (verbalize (.drule i c (a0 :: rest))).any connTok = true := by
      cases i <;> simp [verbalize, List.any_append, connTok]
    have hdr : isDRule (verbalize (.drule i c (a0 :: rest))) = true := by simp [isDRule, hbind, hconn]
    rw [parseCore_drule S hop hdr]
    simp only [verbalize, parseDRule]
    rw [breakConn_append _ _ i (fun t ht => atomTok_conn (atomToks_all c t ht))]
    have hs := splitTok_sepBy (.kw .andKw) (danteToks a0) (rest.map danteToks)
      (by simpa using no_and_dantes (a0 :: rest))
    have h0 := danteOf_danteToks S a0 (hall a0 List.mem_cons_self) (hant a0 List.mem_cons_self)
    have hr := dantes_comp S rest (fun a h => hall a (List.mem_cons_of_mem _ h))
      (fun a h => hant a (List.mem_cons_of_mem _ h))
    have hna : breakAgg (danteToks a0) = none := breakAgg_none (danteToks_no_agg a0)
    simp [consAtoms, parseAtom_atomToks S c hc', hs, h0, hr, hna]
  | agg i c v f x as =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨hc', -⟩, hall⟩, -⟩, -⟩, hcq⟩, hant⟩ := h
    have hhd : c.r.head ≠ [] := by
      simp only [atomOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc'
      exact hc'.1.2
    have hop : opens (verbalize (.agg i c v f x as)) = false := by
      obtain ⟨h0, hs, hh⟩ : ∃ h0 hs, c.r.head = h0 :: hs := by
        cases e : c.r.head with
        | nil => exact absurd e hhd
        | cons h0 hs => exact ⟨h0, hs, rfl⟩
      have hq := headQ_of_unquantified hcq
      simp only [verbalize, atomToks]
      rw [hh]
      generalize (c.ts.headD {}).q = q at hq
      cases q <;> first | rfl | exact absurd rfl hq
    have hbind : (verbalize (.agg i c v f x as)).any bindTok = true := by
      simp only [verbalize, List.any_append, List.any_cons, any_sepBy bindTok (.kw .andKw) rfl, aggToks,
        List.any_map]
      cases i <;> simp [bindTok]
    have hconn : (verbalize (.agg i c v f x as)).any connTok = true := by
      cases i <;> simp [verbalize, List.any_append, connTok]
    have hdr : isDRule (verbalize (.agg i c v f x as)) = true := by simp [isDRule, hbind, hconn]
    rw [parseCore_drule S hop hdr]
    simp only [verbalize, parseDRule]
    rw [breakConn_append _ _ i (fun t ht => atomTok_conn (atomToks_all c t ht))]
    have hs := splitTok_sepBy (.kw .andKw) (aggToks v f x) (as.map danteToks)
      (by
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact no_and_aggToks v f x
        · exact no_and_dantes as y hy)
    have hr := dantes_comp S as hall hant
    simp [consAtoms, parseAtom_atomToks S c hc', hs, breakAgg_aggToks, hr]
  | jrule i cs as =>
    simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨h2, hcs⟩, hne⟩, hall⟩, hb⟩, hcq⟩, hant⟩ := h
    obtain ⟨c, crest, rfl⟩ : ∃ c crest, cs = c :: crest := by
      cases cs with
      | nil => simp at h2
      | cons c crest => exact ⟨c, crest, rfl⟩
    obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, as = a0 :: rest := by
      cases as with
      | nil => exact absurd rfl hne
      | cons a0 rest => exact ⟨a0, rest, rfl⟩
    have hc0 := hcs c List.mem_cons_self
    have hhd : c.r.head ≠ [] := by
      simp only [atomOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc0
      exact hc0.1.2
    have ev : verbalize (.jrule i (c :: crest) (a0 :: rest)) = sepBy (.kw .andKw) ((c :: crest).map atomToks) ++
        .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) ((a0 :: rest).map danteToks) := rfl
    have hop : opens (verbalize (.jrule i (c :: crest) (a0 :: rest))) = false := by
      obtain ⟨h0, hs, hh⟩ : ∃ h0 hs, c.r.head = h0 :: hs := by
        cases e : c.r.head with
        | nil => exact absurd e hhd
        | cons h0 hs => exact ⟨h0, hs, rfl⟩
      have hq := headQ_of_unquantified (hcq c List.mem_cons_self)
      rw [ev]
      simp only [List.map_cons, sepBy, atomToks]
      rw [hh]
      generalize (c.ts.headD {}).q = q at hq
      cases q <;> first | rfl | exact absurd rfl hq
    have hbind : (verbalize (.jrule i (c :: crest) (a0 :: rest))).any bindTok = true := by
      rw [ev, List.any_eq_true]
      rcases hb with hb | hb
      · obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp hb
        obtain ⟨t, ht, htb⟩ := List.any_eq_true.mp hx'
        exact ⟨t, List.mem_append_left _ (mem_sepBy_of (List.mem_map_of_mem hx) ht), htb⟩
      · obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp hb
        obtain ⟨t, ht, htb⟩ := List.any_eq_true.mp hx'
        have hd : t ∈ danteToks x := by simp only [danteToks]; exact List.mem_append_right _ ht
        exact ⟨t, List.mem_append_right _ (List.mem_cons_of_mem _ (mem_sepBy_of (List.mem_map_of_mem hx) hd)), htb⟩
    have hconn : (verbalize (.jrule i (c :: crest) (a0 :: rest))).any connTok = true := by
      rw [ev, List.any_eq_true]
      exact ⟨_, List.mem_append_right _ List.mem_cons_self, by cases i <;> rfl⟩
    have hdr : isDRule (verbalize (.jrule i (c :: crest) (a0 :: rest))) = true := by simp [isDRule, hbind, hconn]
    have hx : ∀ t ∈ sepBy (.kw .andKw) ((c :: crest).map atomToks), connTok t = false := by
      intro t ht
      rcases sepBy_mem ht with rfl | ⟨y, hy, hm⟩
      · rfl
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
        exact atomTok_conn (atomToks_all d t hm)
    rw [parseCore_drule S hop hdr, ev]
    simp only [parseDRule]
    rw [breakConn_append _ _ i hx]
    have hs := splitTok_sepBy (.kw .andKw) (danteToks a0) (rest.map danteToks)
      (by simpa using no_and_dantes (a0 :: rest))
    have hsc := splitTok_sepBy (.kw .andKw) (atomToks c) (crest.map atomToks) (by
      intro y hy hm
      rcases List.mem_cons.mp hy with rfl | hy
      · exact atomTok_ne (atomToks_all c _ hm) .andKw (by decide) rfl
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hy
        exact atomTok_ne (atomToks_all d _ hm) .andKw (by decide) rfl)
    have hpre' : parseAtom S (sepBy (.kw .andKw) (atomToks c :: crest.map atomToks)) = none := by
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, crest = d :: ds := by
        cases crest with
        | nil => simp at h2
        | cons d ds => exact ⟨d, ds, rfl⟩
      exact parseAtom_none_of_kw S (k := .andKw) (by decide) (by simp [sepBy])
    have h0 := danteOf_danteToks S a0 (hall a0 List.mem_cons_self) (hant a0 List.mem_cons_self)
    have hr := dantes_comp S rest (fun a h => hall a (List.mem_cons_of_mem _ h))
      (fun a h => hant a (List.mem_cons_of_mem _ h))
    have hm := atoms_comp S crest (fun d h => hcs d (List.mem_cons_of_mem _ h))
    have hcons : consAtoms S (sepBy (.kw .andKw) (atomToks c :: crest.map atomToks)) = some (c :: crest) := by
      simp [consAtoms, hsc, hpre', parseAtom_atomToks S c hc0, hm]
    obtain ⟨d, ds, rfl⟩ : ∃ d ds, crest = d :: ds := by
      cases crest with
      | nil => simp at h2
      | cons d ds => exact ⟨d, ds, rfl⟩
    simp only [List.map_cons] at hcons
    simp [hs, hcons, h0, hr]

theorem ws_ne_deon (w : Words) (r : List Tok) (hr : ∀ d' r', r ≠ .kw (.deon d') :: r') :
    ∀ d rest, ws w ++ r ≠ .kw (.deon d) :: rest := by
  intro d rest e
  cases w with
  | nil => exact hr d rest (by simpa [ws] using e)
  | cons x xs => simp [ws] at e

/-- Only a modality's primary reading opens with a modality. -/
theorem verbalize_not_deon (o : Obj) (hc : ∀ d o', o ≠ .deontic d o') (hi : ∀ as, o ≠ .impossible true as) :
    ∀ d rest, verbalize o ≠ .kw (.deon d) :: rest := by
  cases o with
  | impossible dd as =>
    cases dd with
    | true => exact absurd rfl (hi as)
    | false => intro d rest e; simp [verbalize] at e
  | entityType n m =>
    simpa [verbalize] using ws_ne_deon n _ (by intro d' r' e'; by_cases hm : m = "" <;> simp [refToks, hm] at e')
  | valueType n => simpa [verbalize] using ws_ne_deon n _ (by intro d' r' e'; simp at e')
  | subtype a b => simpa [verbalize] using ws_ne_deon a _ (by intro d' r' e'; simp at e')
  | objectifies n r => simpa [verbalize] using ws_ne_deon n _ (by intro d' r' e'; simp at e')
  | factType r dd =>
    cases dd with
    | true => simpa [verbalize] using ws_ne_deon r.words _ (by intro d' r' e'; simp at e')
    | false => simpa [verbalize] using ws_ne_deon r.words [] (by intro d' r' e'; simp at e')
  | ring k r => simpa [verbalize] using ws_ne_deon r.words _ (by intro d' r' e'; simp at e')
  | readings r as dd =>
    intro d rest e
    simp only [verbalize, List.map_cons, sepBy, List.append_assoc] at e
    cases hw : r.words with
    | cons x xs => rw [hw] at e; simp [ws] at e
    | nil =>
      rw [hw] at e
      cases as with
      | cons a as => simp [ws] at e
      | nil => cases dd <;> simp [ws] at e
  | fact r vs => simpa [verbalize, factToks] using ws_ne_deon r.unbind.head _ (by intro d' r' e'; simp at e')
  | rule i c as => simpa [verbalize] using ws_ne_deon c.words _ (by intro d' r' e'; cases i <;> simp at e')
  | deontic d' o' => exact absurd rfl (hc d' o')
  | drule i c as =>
    intro d rest e
    simp only [verbalize] at e
    cases ha : atomToks c with
    | nil => rw [ha] at e; cases i <;> simp at e
    | cons x xs =>
      rw [ha] at e
      simp only [List.cons_append, List.cons.injEq] at e
      have hx : x ∈ atomToks c := by rw [ha]; exact List.mem_cons_self
      exact atomTok_ne (atomToks_all c x hx) (.deon d) rfl e.1
  | agg i c v f x as =>
    intro d rest e
    simp only [verbalize] at e
    cases ha : atomToks c with
    | nil => rw [ha] at e; cases i <;> simp at e
    | cons x xs =>
      rw [ha] at e
      simp only [List.cons_append, List.cons.injEq] at e
      have hx : x ∈ atomToks c := by rw [ha]; exact List.mem_cons_self
      exact atomTok_ne (atomToks_all c x hx) (.deon d) rfl e.1
  | jrule i cs as =>
    intro d rest e
    simp only [verbalize] at e
    cases hs : sepBy (.kw .andKw) (cs.map atomToks) with
    | nil => rw [hs] at e; cases i <;> simp at e
    | cons x xs =>
      rw [hs] at e
      simp only [List.cons_append, List.cons.injEq] at e
      have hx : x ∈ sepBy (.kw .andKw) (cs.map atomToks) := by rw [hs]; exact List.mem_cons_self
      rcases sepBy_mem hx with hx | ⟨y, hy, hm⟩
      · subst hx; simp at e
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
        exact atomTok_ne (atomToks_all c x hm) (.deon d) rfl e.1
  | disj b x as => intro d rest e; cases b <;> simp [verbalize] at e
  | _ => intro d rest e; simp [verbalize] at e

/-- The round trip: a well-formed object's primary reading parses back to it. -/
theorem parse_verbalize (o : Obj) (h : wf S o = true) : parse S (verbalize o) = some o := by
  have hraw : parseRaw S (verbalize o) = some o := by
    cases o with
    | deontic d o' =>
      simp only [wf, Bool.and_eq_true] at h
      have hc : ∀ d' o'', o' ≠ .deontic d' o'' := by
        intro d' o'' e; rw [e] at h; simp [isConstraint] at h
      have hi : ∀ as, o' ≠ .impossible true as := by
        intro as e; rw [e] at h; simp [isConstraint] at h
      cases d with
      | obligatory => simp [verbalize, parseRaw, parseCore_verbalize S o' hc hi h.2]
      | forbidden => simp [verbalize, parseRaw, parseConj_constraint S o' h.1, parseCore_verbalize S o' hc hi h.2]
    | impossible d as =>
      cases d with
      | true =>
        simp only [wf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨hne, ha⟩, -⟩, hand⟩, -⟩ := h
        simp [verbalize, parseRaw, parseConj_sepBy S as hne ha hand]
      | false =>
        rw [parseRaw_core S (verbalize_not_deon _ (by intro d o' e; cases e) (by intro as e; cases e))]
        exact parseCore_verbalize S _ (by intro d o' e; cases e) (by intro as e; cases e) h
    | _ =>
      rw [parseRaw_core S (verbalize_not_deon _ (by intro d o' e; cases e) (by intro as e; cases e))]
      exact parseCore_verbalize S _ (by intro d o' e; cases e) (by intro as e; cases e) h
  simp [parse, hraw, h]

/-! ### The subset form is another wording of the same rule

"If some A p some B then that A q that B" says the rule "A q B if A p B": it parses to that rule, so its normal form
is the rule's primary wording, and the two are equivalent. No wording tells a constraint from a derivation. -/

/-- A binary reading with no adjective. -/
def bin (a p b : Words) : BReading := ⟨a, [(p, [], b)], []⟩

/-- The subset form of the rule "a q b if a p b". -/
def subsetForm (a p b q : Words) : List Tok :=
  .kw .ifSome :: (ws (a ++ p) ++ .kw .someKw :: (ws b ++ .kw .thenThat :: (ws (a ++ q) ++ .kw .that :: ws b)))

/-- The subset form parses to the rule its primary wording says. -/
theorem parse_subsetForm (a p b q : Words) (hap : S.pairOK a p = true) (haq : S.pairOK a q = true)
    (hw : wf S (.rule false (bin a q b) [(false, bin a p b)]) = true) :
    parse S (subsetForm a p b q) = some (.rule false (bin a q b) [(false, bin a p b)]) := by
  have hraw : parseRaw S (subsetForm a p b q) = some (.rule false (bin a q b) [(false, bin a p b)]) := by
    simp only [subsetForm, parseRaw, parseCore, parseSubset, breakKw_ws]
    simp [words_ws, S.pair_split a p hap, S.pair_split a q haq, bin]
  simp [parse, hraw, hw]

/-- The subset form's normal form is the rule's primary wording. -/
theorem nf_subsetForm (a p b q : Words) (hap : S.pairOK a p = true) (haq : S.pairOK a q = true)
    (hw : wf S (.rule false (bin a q b) [(false, bin a p b)]) = true) :
    nf (parse S) id verbalize (subsetForm a p b q) =
      some (verbalize (.rule false (bin a q b) [(false, bin a p b)])) := by
  simp [nf, parse_subsetForm S a p b q hap haq hw]

/-- The subset form and the rule's primary wording are equivalent: one sentence. -/
theorem subsetForm_equiv (a p b q : Words) (hap : S.pairOK a p = true) (haq : S.pairOK a q = true)
    (hw : wf S (.rule false (bin a q b) [(false, bin a p b)]) = true) :
    Equiv (parse S) id (subsetForm a p b q) (verbalize (.rule false (bin a q b) [(false, bin a p b)])) := by
  unfold Equiv
  rw [parse_subsetForm S a p b q hap haq hw, parse_verbalize S _ hw]

/-! ### A ring said of its noun

Halpin verbalizes an irreflexive ring by its noun, "No Person is a parent of itself", and NORMA an acyclic one by its
noun and the fact type's reading, "No Person may cycle back to itself via one or more traversals through Person is a
parent of Person". Said so, each parses to the ring said after the reading (parseNo), so its normal form is the ring's
primary wording, and the two are equivalent. -/

/-- An irreflexive ring said of its noun: "No", the noun and the predicate text, then "itself". -/
def itselfForm (a p : Words) : List Tok := .kw .no :: (ws (a ++ p) ++ [.word "itself"])

/-- An acyclic ring said of its noun: "No", the noun, "may cycle back to itself via one or more traversals through"
and the fact type's reading. -/
def cycleForm (r : BReading) : List Tok := .kw .no :: (ws r.head ++ .kw .cyclesBack :: ws r.words)

/-- The irreflexive ring said of its noun parses to the ring its primary wording says. -/
theorem parse_itselfForm (a p : Words) (hap : S.pairOK a p = true)
    (hw : wf S (.ring .irreflexive (bin a p a)) = true) :
    parse S (itselfForm a p) = some (.ring .irreflexive (bin a p a)) := by
  have hwb : wfB S (bin a p a) = true := by simpa [wf] using hw
  have hwords : (bin a p a).words = a ++ p ++ a := by
    simp [bin, BReading.words, BReading.unbind, Reading.words, hyph]
  have hrb : readingB S (a ++ (p ++ a)) = some (bin a p a) := by
    rw [← List.append_assoc, ← hwords]; exact readingB_words S _ hwb
  have e : ws (a ++ p) ++ [Tok.word "itself"] = ws (a ++ p ++ ["itself"]) := by simp [ws]
  have hraw : parseRaw S (itselfForm a p) = some (.ring .irreflexive (bin a p a)) := by
    simp only [itselfForm, parseRaw, parseCore, parseNo, e, breakKw_ws_nil, words_ws]
    simp [S.pair_split a p hap, hrb, bin]
  simp [parse, hraw, hw]

/-- The acyclic ring said of its noun parses to the ring its primary wording says. -/
theorem parse_cycleForm (r : BReading) (hw : wf S (.ring .acyclic r) = true) :
    parse S (cycleForm r) = some (.ring .acyclic r) := by
  have hwb : wfB S r = true := by simpa [wf] using hw
  have hraw : parseRaw S (cycleForm r) = some (.ring .acyclic r) := by
    simp only [cycleForm, parseRaw, parseCore, parseNo, breakKw_ws]
    simp [words_ws, readingB_words S r hwb]
  simp [parse, hraw, hw]

/-- The irreflexive ring said of its noun and its primary wording are equivalent: one sentence. -/
theorem itselfForm_equiv (a p : Words) (hap : S.pairOK a p = true)
    (hw : wf S (.ring .irreflexive (bin a p a)) = true) :
    Equiv (parse S) id (itselfForm a p) (verbalize (.ring .irreflexive (bin a p a))) := by
  unfold Equiv
  rw [parse_itselfForm S a p hap hw, parse_verbalize S _ hw]

/-- The acyclic ring said of its noun and its primary wording are equivalent: one sentence. -/
theorem cycleForm_equiv (r : BReading) (hw : wf S (.ring .acyclic r) = true) :
    Equiv (parse S) id (cycleForm r) (verbalize (.ring .acyclic r)) := by
  unfold Equiv
  rw [parse_cycleForm S r hw, parse_verbalize S _ hw]

/-! ### A ring constraint's long form

Halpin and NORMA verbalize a symmetric, asymmetric, transitive or intransitive ring with subscripts telling the two or
three instances of its noun apart, its antecedents first: `If A1 R A2 then A2 R A1`, `If A1 R A2 then it is impossible
that A2 R A1`, `If A1 R A2 and A2 R A3 then A1 R A3` and `If A1 R A2 and A2 R A3 then it is impossible that A1 R A3`.
Said so, a ring whose reading says no "then" parses to the ring its primary wording says (parse_ifRingForm), and the
two are one sentence (ifRingForm_equiv). -/

/-- A fact of a homogeneous binary reading said with subscripts: the noun and its first subscript, the predicate text,
the noun again and its second subscript. -/
def ringToks (a p : Words) (i j : Nat) : List Tok := ws a ++ .sub i :: (ws (p ++ a) ++ [.sub j])

/-- A ring constraint's long form: "If", its antecedents, "and" between each two, "then", "it is impossible that" for
an asymmetric or intransitive ring, and its consequent. -/
def ifRingForm (a p : Words) (ante : List (Nat × Nat)) (imp : Bool) (c : Nat × Nat) : List Tok :=
  .kw .ifOpen :: (sepBy (.kw .andKw) (ante.map fun x => ringToks a p x.1 x.2) ++ .word "then" ::
    ((if imp then [.kw .impossible] else []) ++ ringToks a p c.1 c.2))

theorem breakSub_ws (a : Words) (i : Nat) (rest : List Tok) :
    breakSub (ws a ++ .sub i :: rest) = some (ws a, i, rest) := by
  induction a with
  | nil => simp [breakSub, ws]
  | cons x xs ih => simp_all [breakSub, ws]

theorem ringAtom_ringToks (a p : Words) (i j : Nat) : ringAtom (ringToks a p i j) = some (a, p, i, j) := by
  have hl : (ws (p ++ a) ++ [Tok.sub j]).getLast? = some (.sub j) := by simp
  have hd : (ws (p ++ a) ++ [Tok.sub j]).dropLast = ws (p ++ a) := by simp
  simp only [ringAtom, ringToks, breakSub_ws, hl, hd, words_ws]
  simp [List.reverse_append, stripPrefix_append]

theorem ringAtoms_map (a p : Words) (l : List (Nat × Nat)) :
    ringAtoms (l.map fun x => ringToks a p x.1 x.2) = some (l.map fun x => (a, p, x.1, x.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ringAtoms, ringAtom_ringToks, ih]

theorem impOf_ringToks (a p : Words) (i j : Nat) : impOf (ringToks a p i j) = (false, ringToks a p i j) := by
  cases a <;> rfl

theorem ringToks_no_kw (a p : Words) (i j : Nat) (k : Kw) : .kw k ∉ ringToks a p i j := by
  simp [ringToks, ws]

theorem breakThen_word (x rest : List Tok) (hx : ∀ t ∈ x, t ≠ .kw .thenThat ∧ t ≠ .word "then") :
    breakThen (x ++ .word "then" :: rest) = some (x, rest) := by
  induction x with
  | nil => simp [breakThen]
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := hx t List.mem_cons_self
    simp [breakThen, h1, h2, ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))]

/-- No token of a ring's antecedents is "then", alone or in "then that", where its reading says no "then". -/
theorem ringAnte_then (a p : Words) (l : List (Nat × Nat)) (ht : "then" ∉ a ++ p) :
    ∀ t ∈ sepBy (.kw .andKw) (l.map fun x => ringToks a p x.1 x.2), t ≠ .kw .thenThat ∧ t ≠ .word "then" := by
  intro t h
  rcases sepBy_mem h with e | ⟨y, hy, hm⟩
  · subst e; simp
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp_all [ringToks, ws]

/-- A ring said in its long form parses to the ring its primary wording says. -/
theorem parse_ifRingForm (a p : Words) (ante : List (Nat × Nat)) (imp : Bool) (c : Nat × Nat) (k : Ring)
    (hk : ringOfPattern ante imp c = some k) (ht : "then" ∉ a ++ p) (hw : wf S (.ring k (bin a p a)) = true) :
    parse S (ifRingForm a p ante imp c) = some (.ring k (bin a p a)) := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, ante = x :: l := by
    cases ante with
    | nil => simp [ringOfPattern] at hk
    | cons x l => exact ⟨x, l, rfl⟩
  have hb := breakThen_word (sepBy (.kw .andKw) ((x :: l).map fun x => ringToks a p x.1 x.2))
    ((if imp then [.kw .impossible] else []) ++ ringToks a p c.1 c.2) (ringAnte_then a p (x :: l) ht)
  have hs := splitTok_sepBy (.kw .andKw) (ringToks a p x.1 x.2) (l.map fun x => ringToks a p x.1 x.2)
    (by
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨z, _, rfl⟩ <;> exact ringToks_no_kw _ _ _ _ _)
  have hi : impOf ((if imp then [.kw .impossible] else []) ++ ringToks a p c.1 c.2) =
      (imp, ringToks a p c.1 c.2) := by
    cases imp
    · simpa using impOf_ringToks a p c.1 c.2
    · simp [impOf]
  have hxs := ringAtoms_map a p (x :: l)
  simp only [List.map_cons] at hb hs hxs
  have hraw : parseRaw S (ifRingForm a p (x :: l) imp c) = some (.ring k (bin a p a)) := by
    simp only [ifRingForm, parseRaw, parseCore, parseIfRing, List.map_cons, hb, hi, hs, hxs, ringAtom_ringToks]
    simp [hk, bin, Function.comp_def, Prod.eta]
  simp [parse, hraw, hw]

/-- A ring said in its long form and its primary wording are equivalent: one sentence. -/
theorem ifRingForm_equiv (a p : Words) (ante : List (Nat × Nat)) (imp : Bool) (c : Nat × Nat) (k : Ring)
    (hk : ringOfPattern ante imp c = some k) (ht : "then" ∉ a ++ p) (hw : wf S (.ring k (bin a p a)) = true) :
    Equiv (parse S) id (ifRingForm a p ante imp c) (verbalize (.ring k (bin a p a))) := by
  unfold Equiv
  rw [parse_ifRingForm S a p ante imp c k hk ht hw, parse_verbalize S _ hw]

/-! ### NORMA's wording of a uniqueness over a combination of roles

NORMA verbalizes a uniqueness spanning a combination of a fact type's roles `In each population of` its reading,
`each`, the nouns of those roles and `combination occurs at most once`. Said so, it parses to the uniqueness Halpin's
wording says (parse_inEachForm), and the two are one sentence (inEachForm_equiv). -/

/-- A uniqueness over a combination of roles said as NORMA verbalizes it. -/
def inEachForm (ns : List Words) (r : BReading) : List Tok :=
  .kw .inEachPopulationOf :: (ws r.words ++ .kw .comma :: .word "each" ::
    (sepBy (.kw .comma) (ns.map ws) ++ [.kw .combinationOnce]))

/-- A uniqueness over a combination of roles said as NORMA verbalizes it parses to the uniqueness Halpin's wording
says. -/
theorem parse_inEachForm (ns : List Words) (r : BReading) (hw : wf S (.combination ns r) = true) :
    parse S (inEachForm ns r) = some (.combination ns r) := by
  have hw' := hw
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw'
  obtain ⟨⟨hlen, _⟩, hr⟩ := hw'
  obtain ⟨n0, n1, rest, rfl⟩ := two_le hlen
  have hb := breakAt_append .comma (ws r.words)
    (.word "each" :: (sepBy (.kw .comma) ((n0 :: n1 :: rest).map ws) ++ [.kw .combinationOnce])) (ws_no_kw _ _)
  have hc := breakAt_append .combinationOnce (sepBy (.kw .comma) ((n0 :: n1 :: rest).map ws)) []
    (kw_not_mem_sepBy_ws .combinationOnce .comma (by decide) _)
  have hs := splitTok_sepBy (.kw .comma) (ws n0) ((n1 :: rest).map ws)
    (by simpa using no_kw_chunks .comma (n0 :: n1 :: rest))
  have ha := allWords_map (n0 :: n1 :: rest)
  simp only [List.map_cons] at hb hc hs ha
  have hraw : parseRaw S (inEachForm (n0 :: n1 :: rest) r) = some (.combination (n0 :: n1 :: rest) r) := by
    simp only [inEachForm, parseRaw, parseCore, parseInEach, List.map_cons, hb, hc, hs, ha, words_ws]
    simp [readingB_words S r hr]
  simp [parse, hraw, hw]

/-- A uniqueness over a combination of roles said as NORMA verbalizes it and Halpin's wording are equivalent: one
sentence. -/
theorem inEachForm_equiv (ns : List Words) (r : BReading) (hw : wf S (.combination ns r) = true) :
    Equiv (parse S) id (inEachForm ns r) (verbalize (.combination ns r)) := by
  unfold Equiv
  rw [parse_inEachForm S ns r hw, parse_verbalize S _ hw]

/-! ### A bound rule said antecedents first

Halpin verbalizes a subset constraint antecedents first: "If some A p some B and that A r some C then that A q that C".
Said so, a rule bound to its variables parses to that rule (parseIfThen), so its normal form is the rule's primary
wording, consequent first, and the two are equivalent. The subset form above is one such sentence, read as the rule
over bare nouns it says. -/

/-- The consequent said after "then", "then that" one keyword where the consequent opens with "that". -/
def thenToks (c : Atom) : List Tok :=
  match atomToks c with
  | .kw .that :: rest => .kw .thenThat :: rest
  | ts => .word "then" :: ts

/-- What follows "If some" in a rule said antecedents first: its first antecedent after that "some", each further
antecedent after "and", then its consequent after "then". -/
def ifThenRest (c : Atom) (as : List (Bool × Atom)) : List Tok :=
  (sepBy (.kw .andKw) (as.map danteToks)).drop 1 ++ thenToks c

/-- A rule bound to its variables said antecedents first. -/
def ifThenToks (c : Atom) (as : List (Bool × Atom)) : List Tok := .kw .ifSome :: ifThenRest c as

theorem breakThen_append (c : Atom) (x : List Tok) (hx : ∀ t ∈ x, t ≠ .kw .thenThat ∧ t ≠ .word "then") :
    breakThen (x ++ thenToks c) = some (x, atomToks c) := by
  induction x with
  | nil =>
    simp only [List.nil_append, thenToks]
    split
    · rename_i rest h; simp [breakThen, h]
    · simp [breakThen]
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := hx t List.mem_cons_self
    simp [breakThen, h1, h2, ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))]

/-- No antecedent's token is "then", alone or in "then that", where no antecedent's reading says the word "then". -/
theorem dantes_then (as : List (Bool × Atom)) (h : ∀ a ∈ as, .word "then" ∉ atomToks a.2) :
    ∀ t ∈ sepBy (.kw .andKw) (as.map danteToks), t ≠ .kw .thenThat ∧ t ≠ .word "then" := by
  intro t ht
  rcases sepBy_mem ht with e | ⟨y, hy, hm⟩
  · subst e; simp
  · simp only [List.mem_map] at hy
    obtain ⟨⟨neg, a⟩, ha, rfl⟩ := hy
    simp only [danteToks, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp only [List.mem_singleton] at hm
        subst hm; simp
      · simp at hm
    · exact ⟨atomTok_ne (atomToks_all a _ hm) .thenThat (by decide), fun e => h _ ha (e ▸ hm)⟩

/-- A rule said antecedents first, its first antecedent said and opening with "some", parses to the rule. -/
theorem parseIfThen_ifThen (c a : Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hc : atomOK S c = true) (hok : ∀ b ∈ (false, a) :: as, atomOK S b.2 = true)
    (hant : ∀ b ∈ (false, a) :: as, anteOK b = true) (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2) :
    parseIfThen S (ifThenRest c ((false, a) :: as)) = some (.drule false c ((false, a) :: as)) := by
  have hd : danteToks (false, a) = .kw .someKw :: (atomToks a).tail := by
    have e : atomToks a = .kw .someKw :: (atomToks a).tail := by
      unfold atomToks; rw [hq]; rfl
    simp only [danteToks, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    exact e
  have hL : sepBy (.kw .andKw) (((false, a) :: as).map danteToks) =
      .kw .someKw :: ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) := by
    simp only [List.map_cons, sepBy, hd, List.cons_append]
  have hx : ∀ t ∈ (atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·),
      t ≠ .kw .thenThat ∧ t ≠ .word "then" :=
    fun t ht => dantes_then _ hthen t (by rw [hL]; exact List.mem_cons_of_mem _ ht)
  have hs : splitTok (.kw .andKw) ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) =
      ((atomToks a).tail, as.map danteToks) := by
    have h := splitTok_sepBy (.kw .andKw) (danteToks (false, a)) (as.map danteToks)
      (by simpa using no_and_dantes ((false, a) :: as))
    have e : sepBy (.kw .andKw) (danteToks (false, a) :: as.map danteToks) =
        .kw .someKw :: ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) := by
      simpa using hL
    rw [e, hd] at h
    simp only [splitTok] at h
    rw [if_neg (by decide)] at h
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  unfold parseIfThen ifThenRest
  rw [hL, List.drop_one, List.tail_cons, breakThen_append c _ hx]
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rw [← hd, ← List.map_cons, dantes_map S _ hok hant]
  simp [parseAtom_atomToks S c hc]

/-- A rule bound to its variables, said antecedents first, its first antecedent said and opening with "some", parses
to the rule, where the sentence is not the subset form, whose rule over bare nouns it then says (parse_subsetForm). -/
theorem parse_ifThen (c a : Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hs : parseSubset S (ifThenRest c ((false, a) :: as)) = none)
    (hw : wf S (.drule false c ((false, a) :: as)) = true) :
    parse S (ifThenToks c ((false, a) :: as)) = some (.drule false c ((false, a) :: as)) := by
  have hw' := hw
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw'
  have hraw : parseRaw S (ifThenToks c ((false, a) :: as)) = some (.drule false c ((false, a) :: as)) := by
    simp only [ifThenToks, parseRaw, parseCore, hs]
    exact parseIfThen_ifThen S c a as hq hw'.1.1.1.1.1 hw'.1.1.1.2 hw'.2 hthen
  simp [parse, hraw, hw]

/-- A rule said antecedents first and its primary wording are equivalent: one sentence. -/
theorem ifThen_equiv (c a : Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hs : parseSubset S (ifThenRest c ((false, a) :: as)) = none)
    (hw : wf S (.drule false c ((false, a) :: as)) = true) :
    Equiv (parse S) id (ifThenToks c ((false, a) :: as)) (verbalize (.drule false c ((false, a) :: as))) := by
  unfold Equiv
  rw [parse_ifThen S c a as hq hthen hs hw, parse_verbalize S _ hw]

/-- What follows "If some" in a join subset said antecedents first: its antecedents as a rule's, then its consequent's
first atom after "then", and each further atom after "and". -/
def ifThenRestJ (c : Atom) (cs : List Atom) (as : List (Bool × Atom)) : List Tok :=
  (sepBy (.kw .andKw) (as.map danteToks)).drop 1 ++ (thenToks c ++ (cs.map atomToks).flatMap (.kw .andKw :: ·))

/-- A join subset said antecedents first. -/
def ifThenToksJ (c : Atom) (cs : List Atom) (as : List (Bool × Atom)) : List Tok := .kw .ifSome :: ifThenRestJ c cs as

theorem breakThen_append_tail (c : Atom) (x y : List Tok) (hx : ∀ t ∈ x, t ≠ .kw .thenThat ∧ t ≠ .word "then") :
    breakThen (x ++ (thenToks c ++ y)) = some (x, atomToks c ++ y) := by
  induction x with
  | nil =>
    simp only [List.nil_append, thenToks]
    split
    · rename_i rest h; simp [breakThen, h]
    · simp [breakThen]
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := hx t List.mem_cons_self
    simp [breakThen, h1, h2, ih (fun u hu => hx u (List.mem_cons_of_mem _ hu))]

/-- A join subset said antecedents first, its first antecedent said and opening with "some", parses to it. -/
theorem parseIfThen_ifThenJ (c a : Atom) (cs : List Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hne : cs ≠ []) (hc : ∀ x ∈ c :: cs, atomOK S x = true) (hok : ∀ b ∈ (false, a) :: as, atomOK S b.2 = true)
    (hant : ∀ b ∈ (false, a) :: as, anteOK b = true) (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2) :
    parseIfThen S (ifThenRestJ c cs ((false, a) :: as)) = some (.jrule false (c :: cs) ((false, a) :: as)) := by
  have hd : danteToks (false, a) = .kw .someKw :: (atomToks a).tail := by
    have e : atomToks a = .kw .someKw :: (atomToks a).tail := by
      unfold atomToks; rw [hq]; rfl
    simp only [danteToks, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    exact e
  have hL : sepBy (.kw .andKw) (((false, a) :: as).map danteToks) =
      .kw .someKw :: ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) := by
    simp only [List.map_cons, sepBy, hd, List.cons_append]
  have hx : ∀ t ∈ (atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·),
      t ≠ .kw .thenThat ∧ t ≠ .word "then" :=
    fun t ht => dantes_then _ hthen t (by rw [hL]; exact List.mem_cons_of_mem _ ht)
  have hs : splitTok (.kw .andKw) ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) =
      ((atomToks a).tail, as.map danteToks) := by
    have h := splitTok_sepBy (.kw .andKw) (danteToks (false, a)) (as.map danteToks)
      (by simpa using no_and_dantes ((false, a) :: as))
    have e : sepBy (.kw .andKw) (danteToks (false, a) :: as.map danteToks) =
        .kw .someKw :: ((atomToks a).tail ++ (as.map danteToks).flatMap (.kw .andKw :: ·)) := by
      simpa using hL
    rw [e, hd] at h
    have hk : (Tok.kw .someKw = Tok.kw .andKw) = False := eq_false (by decide)
    simp only [splitTok, hk, ↓reduceIte, Prod.mk.injEq, List.cons.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  have hnone : parseAtom S (sepBy (.kw .andKw) (atomToks c :: cs.map atomToks)) = none := by
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact parseAtom_none_of_kw S (k := .andKw) (by decide) (by simp [sepBy])
  have hsc : splitTok (.kw .andKw) (sepBy (.kw .andKw) (atomToks c :: cs.map atomToks)) =
      (atomToks c, cs.map atomToks) := by
    apply splitTok_sepBy
    intro y hy hm
    rcases List.mem_cons.mp hy with rfl | hy
    · exact atomTok_ne (atomToks_all c _ hm) .andKw (by decide) rfl
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
      exact atomTok_ne (atomToks_all z _ hm) .andKw (by decide) rfl
  have e : atomToks c ++ (cs.map atomToks).flatMap (.kw .andKw :: ·) =
      sepBy (.kw .andKw) (atomToks c :: cs.map atomToks) := rfl
  unfold parseIfThen ifThenRestJ
  rw [hL, List.drop_one, List.tail_cons, breakThen_append_tail c _ _ hx, e]
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rw [← hd, ← List.map_cons, dantes_map S _ hok hant]
  simp [hnone, hsc, parseAtom_atomToks S c (hc c List.mem_cons_self),
    atoms_comp S cs (fun x hx => hc x (List.mem_cons_of_mem _ hx))]

/-- A join subset said antecedents first, its first antecedent said and opening with "some", parses to it, where the
sentence is not the subset form. -/
theorem parse_ifThenJ (c a : Atom) (cs : List Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hs : parseSubset S (ifThenRestJ c cs ((false, a) :: as)) = none)
    (hw : wf S (.jrule false (c :: cs) ((false, a) :: as)) = true) :
    parse S (ifThenToksJ c cs ((false, a) :: as)) = some (.jrule false (c :: cs) ((false, a) :: as)) := by
  have hw' := hw
  simp only [wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hw'
  obtain ⟨⟨⟨⟨⟨⟨h2, hcs⟩, -⟩, hall⟩, -⟩, -⟩, hant⟩ := hw'
  have hne : cs ≠ [] := by rintro rfl; simp at h2
  have hraw : parseRaw S (ifThenToksJ c cs ((false, a) :: as)) =
      some (.jrule false (c :: cs) ((false, a) :: as)) := by
    simp only [ifThenToksJ, parseRaw, parseCore, hs]
    exact parseIfThen_ifThenJ S c a cs as hq hne hcs hall hant hthen
  simp [parse, hraw, hw]

/-- A join subset said antecedents first and its primary wording are equivalent: one sentence. -/
theorem ifThenJ_equiv (c a : Atom) (cs : List Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hs : parseSubset S (ifThenRestJ c cs ((false, a) :: as)) = none)
    (hw : wf S (.jrule false (c :: cs) ((false, a) :: as)) = true) :
    Equiv (parse S) id (ifThenToksJ c cs ((false, a) :: as)) (verbalize (.jrule false (c :: cs) ((false, a) :: as))) :=
  by
  unfold Equiv
  rw [parse_ifThenJ S c a cs as hq hthen hs hw, parse_verbalize S _ hw]

/-! ### For each, if, then

NORMA verbalizes a constraint over a role path with the noun the path opens on said first, `For each Project, if that
Project has some Start Date and that Project has some End Date then that Start Date is before that End Date`. It is the
rule said antecedents first, whose first antecedent's first role "If some" says "some". -/

/-- A rule bound to its variables, said antecedents first after "For each" and the noun of its first role. -/
def forEachIfToks (c : Atom) (as : List (Bool × Atom)) : List Tok :=
  .kw .forEach :: (nameToks ((as.headD (false, ⟨⟨[], [], []⟩, []⟩)).2.r.head,
      ((as.headD (false, ⟨⟨[], [], []⟩, []⟩)).2.ts.headD {}).sub) ++
    .kw .comma :: .kw .ifKw :: .kw .that :: ifThenRest c as)

/-- No token of a rule said antecedents first is an "or" between clauses. -/
theorem orKw_not_ifThenRest (c : Atom) (as : List (Bool × Atom)) : .kw .orKw ∉ ifThenRest c as := by
  intro h
  rcases List.mem_append.mp h with h | h
  · rcases sepBy_mem (List.mem_of_mem_drop h) with e | ⟨y, hy, hm⟩
    · cases e
    · obtain ⟨⟨neg, a⟩, -, rfl⟩ := List.mem_map.mp hy
      simp only [danteToks, List.mem_append] at hm
      rcases hm with hm | hm
      · split at hm <;> simp at hm
      · exact orKw_not_atomToks a hm
  · unfold thenToks at h
    split at h
    · rename_i rest e
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact orKw_not_atomToks c (by rw [e]; exact List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact orKw_not_atomToks c h

/-- A rule bound to its variables, its first antecedent said and opening with "some", parses to the rule where it is
said after "For each" and that antecedent's noun. -/
theorem parse_forEachIf (c a : Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hw : wf S (.drule false c ((false, a) :: as)) = true) :
    parse S (forEachIfToks c ((false, a) :: as)) = some (.drule false c ((false, a) :: as)) := by
  have hw' := hw
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw'
  have hpar := parseIfThen_ifThen S c a as hq hw'.1.1.1.1.1 hw'.1.1.1.2 hw'.2 hthen
  let n : Words × Option Nat := (a.r.head, (a.ts.headD {}).sub)
  let post := ifThenRest c ((false, a) :: as)
  let rest : List Tok := nameToks n ++ .kw .comma :: .kw .ifKw :: .kw .that :: post
  have hopen : choiceOpens rest = false := by
    simp only [choiceOpens, rest, breakKw_noKw _ _ _ (nameToks_noKw n)]
  have hor : Tok.kw .orKw ∉ rest := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact nameToks_noKw n _ h _ rfl
    · simp only [List.mem_cons, Tok.kw.injEq, reduceCtorEq, false_or] at h
      exact orKw_not_ifThenRest c _ h
  have hif : Tok.kw .ifKw ∈ rest := by simp [rest]
  have hcomma : Tok.kw .comma ∉ nameToks n := fun h => nameToks_noKw n _ h _ rfl
  have hcore : parseForEachIf S rest = some (.drule false c ((false, a) :: as)) := by
    simp only [parseForEachIf, rest, breakAt_append _ _ _ hcomma, nameOf_nameToks, post, hpar]
    simp [firstRole, n]
  have hraw : parseRaw S (forEachIfToks c ((false, a) :: as)) = some (.drule false c ((false, a) :: as)) := by
    show parseRaw S (.kw .forEach :: rest) = _
    simp only [parseRaw, parseCore, hopen, hor, hif, Bool.false_eq_true, ↓reduceIte]
    exact hcore
  simp [parse, hraw, hw]

/-- A rule said after "For each" and its first noun and its primary wording are equivalent: one sentence. -/
theorem forEachIf_equiv (c a : Atom) (as : List (Bool × Atom)) (hq : (a.ts.headD {}).q = .some)
    (hthen : ∀ b ∈ (false, a) :: as, .word "then" ∉ atomToks b.2)
    (hw : wf S (.drule false c ((false, a) :: as)) = true) :
    Equiv (parse S) id (forEachIfToks c ((false, a) :: as)) (verbalize (.drule false c ((false, a) :: as))) := by
  unfold Equiv
  rw [parse_forEachIf S c a as hq hthen hw, parse_verbalize S _ hw]

/-! ### A restricted constraint

Halpin reads a restricted constraint, `Each Person who smokes is cancer-prone`, as the subset constraint said
antecedents first, `If some Person smokes then that Person is cancer-prone`: the restriction after "that" is the rule's
antecedent and what follows it its consequent, each said of the noun after "Each". The nouns do not tell where the
restriction ends; the readings the corpus declares do (Core.restrictedIn). It never ends between a noun and what is said
of that noun after it, its value or its subscript (parseRestricted_ofNoun):
`Each Request Context that has Country 'United States' has some Edge Distance Miles` restricts by the Country 'United
States', and its consequent says the value of no role. -/

/-- A "some" the lexer reads as a quantifier, in a sentence that opens with "Each", read as the "some" that binds its
noun in a rule. -/
def someOf : Tok → Tok
  | .kw (.quant .some) => .kw .someKw
  | t => t

/-- What follows "If some" in the rule a restricted constraint says, its noun a and its restriction the first k tokens
of what follows its "that". -/
def restrictedRest (k : Nat) (a : Words) (body : List Tok) : List Tok :=
  ws a ++ (body.map someOf).take k ++ .kw .thenThat :: ws a ++ (body.map someOf).drop k

/-- A token said of the noun before it: its value or its subscript. -/
def ofNoun : Tok → Bool
  | .lit _ | .sub _ => true
  | _ => false

/-- After "Each": the noun before "that", and the rule its restriction, the first k tokens after that "that", and its
consequent, the rest, say antecedents first, where the rest does not open with a token said of the noun before it. -/
def parseRestricted (k : Nat) : List Tok → Option Obj
  | .kw .each :: rest => do
    let (a, body) ← breakAt .that rest
    let a ← words? a
    if ((body.drop k).head?.map ofNoun).getD false then none
    else parseIfThen S (restrictedRest k a body)
  | _ => none

/-- A restricted constraint, under a modality or not, its restriction the first k tokens after its "that", where the
rule it says is well formed. -/
def restricted (k : Nat) (ts : List Tok) : Option Obj :=
  let o := match ts with
    | .kw (.deon d) :: rest => (parseRestricted S k rest).map (Obj.deontic d)
    | ts => parseRestricted S k ts
  o.filter (wf S)

/-- `Each A that P Q` is the rule said antecedents first, `If some A P then that A Q`, where Q does not open with a
token said of the noun P ends with. -/
theorem parseRestricted_ifThen (a : Words) (p q : List Tok) (hq : (q.head?.map ofNoun).getD false = false) :
    parseRestricted S p.length (.kw .each :: ws a ++ .kw .that :: p ++ q) =
      parseIfThen S (ws a ++ p.map someOf ++ .kw .thenThat :: ws a ++ q.map someOf) := by
  have h : (p ++ q)[p.length]? = q.head? := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases q <;> rfl
  simp [parseRestricted, breakAt_append .that (ws a) (p ++ q) (ws_no_kw a .that), words_ws, restrictedRest, h, hq]

/-- A restriction does not end between a noun and its value or its subscript: where what follows it opens with a token
said of the noun before it, the sentence is not read so. -/
theorem parseRestricted_ofNoun (a : Words) (p q : List Tok) (hq : (q.head?.map ofNoun).getD false = true) :
    parseRestricted S p.length (.kw .each :: ws a ++ .kw .that :: p ++ q) = none := by
  have h : (p ++ q)[p.length]? = q.head? := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases q <;> rfl
  simp [parseRestricted, breakAt_append .that (ws a) (p ++ q) (ws_no_kw a .that), words_ws, h, hq]

/-- What a restricted constraint is read as is well formed. -/
theorem wf_of_restricted {k : Nat} {ts : List Tok} {o : Obj} (h : restricted S k ts = some o) : wf S o = true := by
  unfold restricted at h
  exact (Option.filter_eq_some_iff.mp h).2

/-! ### A relative clause

FORML chains a clause on through a relative "that", as NORMA's verbalizer writes a join path whose next fact type reads
first the noun the last one ends with (its back reference, the impersonal pronoun):
`that Plan Change Request is into some Plan that is offered for change` is `that Plan Change Request is into some Plan`
and `that Plan is offered for change`. A "that" is relative where it follows its noun, a word that opens with a capital
or a subscript, as lambda reads one (rpath:relpos); a "that" after predicate text binds the noun after it. A rule's
antecedent, or a fact of facts said together, is read as its clauses, each relative clause a fact of its own whose first
role is the noun the clause before it ends with (relAtoms_that); an antecedent with no relative "that" is the one atom
the parser reads (relAtoms_plain). A denied antecedent says no relative clause: denying one would deny two facts
together, which no antecedent of a rule says. -/

/-- A relative "that" follows its noun: a word that opens with a capital, or a subscript, as lambda reads one
(rpath:relpos, a that after a capitalized word). -/
def relAfter : Tok → Bool
  | .word w => (w.toList.head?.map Char.isUpper).getD false
  | .sub _ => true
  | _ => false

/-- Tokens split at each relative "that", the "that" dropped, the tokens read so far kept reversed in acc. -/
def relSegsAux : List Tok → List Tok → List (List Tok)
  | acc, [] => [acc.reverse]
  | acc, t :: rest =>
    if t == .kw .that && (acc.head?.map relAfter).getD false then acc.reverse :: relSegsAux [] rest
    else relSegsAux (t :: acc) rest

/-- Tokens split at each relative "that": a "that" after a token relAfter holds of. -/
def relSegs (ts : List Tok) : List (List Tok) := relSegsAux [] ts

/-- The tokens of an atom's last noun, its subscript after it where one is said, where the atom ends with that noun:
no text after it and no value said of it. -/
def lastNoun (a : Atom) : Option (List Tok) :=
  if a.r.tail.isEmpty then
    match a.ts.getLast? with
    | some t =>
      if t.val.isNone then some (ws ((a.r.mids.getLast?.map (·.2.2)).getD a.r.head) ++ (t.sub.map Tok.sub).toList)
      else none
    | none => none
  else none

/-- The atoms of relative clauses after the atom a: each clause says "that" and the noun the clause before it ends
with, then its own tokens. -/
def relChain : Atom → List (List Tok) → Option (List Atom)
  | a, [] => some [a]
  | a, s :: ss => do
    let nt ← lastNoun a
    let b ← parseAtom S (.kw .that :: nt ++ s)
    (relChain b ss).map (a :: ·)

/-- The atoms an antecedent says, each relative clause in it an atom of its own. -/
def relAtoms (c : List Tok) : Option (List Atom) :=
  match relSegs c with
  | [] => none
  | s0 :: ss => (parseAtom S s0).bind fun a => relChain S a ss

/-- A bound rule's antecedent, each relative clause in it an antecedent of its own; a denied one says none. -/
def danteRel (c : List Tok) : Option (List (Bool × Atom)) :=
  match c with
  | .kw .notTrue :: rest => (parseAtom S rest).map fun a => [(true, a)]
  | .kw .no :: _ => (parseAtom S c).map fun a => [(true, a)]
  | c => (relAtoms S c).map (·.map ((false, ·)))

/-- A consequent's atoms, "and" or "where" between each two, each relative clause in them an atom of its own:
`that Fact is of some Fact Type that has that Role` says `that Fact is of some Fact Type` and
`that Fact Type has that Role`. -/
def relCons (ts : List Tok) : Option (List Atom) :=
  let p := splitTok (.kw .andKw) ts
  ((p.1 :: p.2).mapM (relAtoms S)).map List.flatten

/-- A rule over its consequent's atoms: one atom is a bound rule's consequent, more a join subset's. -/
def ruleOver (i : Bool) (as : List (Bool × Atom)) : List Atom → Option Obj
  | [] => none
  | [c] => some (.drule i c as)
  | cs => some (.jrule i cs as)

/-- A bound rule, or a join subset, said consequent first whose antecedents say relative clauses. Its consequent is
one reading or the atoms "and" puts apart (consAtoms), and a "that" in it is not read as a relative clause's: the
reading a rule derives may say "that" as its text. -/
def relDRule (ts : List Tok) : Option Obj := do
  let (i, pre, post) ← breakConn ts
  let cs ← consAtoms S pre
  let (a0, as) := splitTok (.kw .andKw) post
  match breakAgg a0 with
  | some _ => none
  | none => do
    let as ← (a0 :: as).mapM (danteRel S)
    ruleOver i as.flatten cs

/-- A bound rule, or a join subset, said antecedents first, "If some" opening it, whose atoms say relative clauses. -/
def relIfThen (rest : List Tok) : Option Obj := do
  let (ante, cons) ← breakThen rest
  let (a0, as) := splitTok (.kw .andKw) ante
  let as ← ((.kw .someKw :: a0) :: as).mapM (danteRel S)
  let cs ← relCons S cons
  ruleOver false as.flatten cs

/-- A bound rule whose antecedents say relative clauses, said consequent first or antecedents first. -/
def relRule : List Tok → Option Obj
  | .kw .ifSome :: rest => relIfThen S rest
  | ts => if isDRule ts then relDRule S ts else none

/-- Facts said together, the word "and" between each two, each relative clause in them a fact of its own. -/
def relConj (ts : List Tok) : Option (List Atom) :=
  let p := splitTok (.word "and") ts
  ((p.1 :: p.2).mapM (relAtoms S)).map List.flatten

/-- A bound rule, or facts said together, that say relative clauses, under a modality or not, as the parser reads
either (parseRaw), where what it says is well formed. -/
def relative (ts : List Tok) : Option Obj :=
  let o : Option Obj := match ts with
    | .kw (.deon .forbidden) :: rest =>
      match relConj S rest with
      | some as => some (.impossible true as)
      | none => (relRule S rest).map (Obj.deontic .forbidden)
    | .kw (.deon d) :: rest => (relRule S rest).map (Obj.deontic d)
    | .kw .impossible :: rest => (relConj S rest).map (Obj.impossible false)
    | ts => relRule S ts
  o.filter (wf S)

/-- Tokens split at each relative "that" make one segment or more. -/
theorem relSegsAux_ne_nil : ∀ (acc s : List Tok), relSegsAux acc s ≠ []
  | acc, [] => by simp [relSegsAux]
  | acc, t :: rest => by
    simp only [relSegsAux]
    split
    · simp
    · exact relSegsAux_ne_nil _ rest

/-- Tokens read before acc's do not move where the tokens after it split. -/
theorem relSegsAux_append_acc (pre : List Tok) : ∀ (s acc : List Tok), acc ≠ [] →
    relSegsAux (acc ++ pre) s = (relSegsAux acc s).modifyHead (pre.reverse ++ ·)
  | [], acc, _ => by simp [relSegsAux]
  | t :: rest, acc, h => by
    have hh : (acc ++ pre).head? = acc.head? := by
      cases acc with
      | nil => exact absurd rfl h
      | cons x xs => simp
    simp only [relSegsAux, hh]
    split
    · simp [List.reverse_append]
    · rw [← List.cons_append]
      exact relSegsAux_append_acc pre rest (t :: acc) (by simp)

/-- Tokens with no relative "that" read as one segment, and what follows them splits as it would after them. -/
theorem relSegsAux_append : ∀ (s u acc : List Tok), relSegsAux acc s = [acc.reverse ++ s] →
    relSegsAux acc (s ++ u) = relSegsAux (s.reverse ++ acc) u
  | [], u, acc, _ => by simp
  | t :: rest, u, acc, h => by
    simp only [relSegsAux] at h
    split at h
    · have := relSegsAux_ne_nil [] rest
      simp only [List.cons.injEq] at h
      obtain ⟨_, h2⟩ := h
      cases hr : relSegsAux [] rest with
      | nil => exact absurd hr this
      | cons _ _ => rw [hr] at h2; simp at h2
    · rename_i hc
      have h' : relSegsAux (t :: acc) rest = [(t :: acc).reverse ++ rest] := by simpa using h
      simp only [List.cons_append, relSegsAux, hc]
      rw [relSegsAux_append rest u (t :: acc) h']
      simp

/-- Tokens with no "that" read as one segment. -/
theorem relSegsAux_noThat : ∀ (s acc : List Tok), (∀ t ∈ s, t ≠ .kw .that) → relSegsAux acc s = [acc.reverse ++ s]
  | [], acc, _ => by simp [relSegsAux]
  | t :: rest, acc, h => by
    have ht : (t == .kw .that) = false := by simpa using h t (by simp)
    simp only [relSegsAux, ht, Bool.false_and]
    rw [relSegsAux_noThat rest (t :: acc) (fun x hx => h x (by simp [hx]))]
    simp

/-- A relative "that" after tokens with none ends their segment. -/
theorem relSegs_that (s0 s1 : List Tok) (h0 : relSegs s0 = [s0])
    (hl : (s0.getLast?.map relAfter).getD false = true) :
    relSegs (s0 ++ .kw .that :: s1) = s0 :: relSegs s1 := by
  unfold relSegs at h0 ⊢
  rw [relSegsAux_append s0 _ [] (by simpa using h0)]
  simp only [List.append_nil, relSegsAux, List.head?_reverse, hl, beq_self_eq_true, Bool.and_self, ite_true,
    List.reverse_reverse]

/-- Tokens with no relative "that" lead the first segment of what follows them, where that opens with no "that". -/
theorem relSegs_lead (p s1 : List Tok) (hp : relSegs p = [p]) (hs : s1.head? ≠ some (.kw .that)) :
    relSegs (p ++ s1) = (relSegs s1).modifyHead (p ++ ·) := by
  unfold relSegs at hp ⊢
  rw [relSegsAux_append p _ [] (by simpa using hp)]
  cases s1 with
  | nil => simp [relSegsAux]
  | cons t rest =>
    have ht : (t == .kw .that) = false := by simpa using hs
    simp only [List.append_nil, relSegsAux, ht, Bool.false_and, List.head?_nil, Option.map_none,
      Option.getD_none, Bool.and_false]
    rw [show t :: p.reverse = [t] ++ p.reverse from rfl, relSegsAux_append_acc p.reverse rest [t] (by simp)]
    simp

/-- An atom's last noun says no "that". -/
theorem lastNoun_noThat {a : Atom} {nt : List Tok} (h : lastNoun a = some nt) : ∀ t ∈ nt, t ≠ .kw .that := by
  unfold lastNoun at h
  split at h
  · split at h
    · split at h
      · cases h
        intro t ht
        simp only [List.mem_append, ws, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at ht
        rcases ht with ⟨w, _, rfl⟩ | ⟨n, _, rfl⟩ <;> simp
      · cases h
    · cases h
  · cases h

/-- An antecedent with no relative "that" says one atom, as the parser reads it. -/
theorem relAtoms_plain {c : List Tok} (h : relSegs c = [c]) : relAtoms S c = (parseAtom S c).map ([·]) := by
  unfold relAtoms
  rw [h]
  cases hc : parseAtom S c <;> simp [relChain, hc]

/-- A relative clause is two clauses: `… B that P`, where the atom before the "that" ends with the noun B, says that
atom and then `that B P`, as lambda reads a relative that (rpath:rel). -/
theorem relAtoms_that {s0 s1 nt : List Tok} {a : Atom} (h0 : relSegs s0 = [s0]) (ha : parseAtom S s0 = some a)
    (hn : lastNoun a = some nt) (hl : (s0.getLast?.map relAfter).getD false = true)
    (hs : s1.head? ≠ some (.kw .that)) :
    relAtoms S (s0 ++ .kw .that :: s1) = (relAtoms S (.kw .that :: nt ++ s1)).map (a :: ·) := by
  have hp : relSegs (.kw .that :: nt) = [.kw .that :: nt] := by
    unfold relSegs
    simp only [relSegsAux, beq_self_eq_true, List.head?_nil, Option.map_none, Option.getD_none, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [relSegsAux_noThat nt _ (lastNoun_noThat hn)]
    simp
  have hl' := relSegs_lead (.kw .that :: nt) s1 hp hs
  unfold relAtoms
  rw [relSegs_that s0 s1 h0 hl, hl']
  cases hr : relSegs s1 with
  | nil => exact absurd hr (relSegsAux_ne_nil [] s1)
  | cons s ss =>
    simp only [List.modifyHead_cons, ha, Option.bind_some, relChain, hn]
    cases hb : parseAtom S (.kw .that :: (nt ++ s)) <;> simp [hb]

/-- What a rule with relative clauses is read as is well formed. -/
theorem wf_of_relative {ts : List Tok} {o : Obj} (h : relative S ts = some o) : wf S o = true := by
  unfold relative at h
  exact (Option.filter_eq_some_iff.mp h).2

/-! ### A subtype's definition

Halpin defines a subtype by the instances of its supertype it holds, said derived:
`Each Male Person is a Person who is of Gender 'M'`. The definition declares the subtype,
`Male Person is a subtype of Person`, and says its population is the supertype's instances that what follows "that"
holds of. -/

/-- Words cut at their first "is a" or "is an": the words before it and those after. -/
def splitIsA : Words → Option (Words × Words)
  | [] => none
  | w :: rest =>
    if w = "is" ∧ (rest.head? = some "a" ∨ rest.head? = some "an") then some ([], rest.drop 1)
    else (splitIsA rest).map fun p => (w :: p.1, p.2)

/-- A subtype's definition after "Each": the subtype, the words before "is a" or "is an"; the supertype, the words
after it up to "that"; and what follows that "that", which the supertype's instances in the subtype satisfy. -/
def definedSubtype : List Tok → Option (Words × Words × List Tok)
  | .kw .each :: rest => do
    let (pre, body) ← breakAt .that rest
    let (a, b) ← splitIsA (← words? pre)
    if a.isEmpty || b.isEmpty then none else some (a, b, body)
  | _ => none

/-- The subtype a definition declares, where its two nouns are nouns. -/
def definedSubtypeOf (ts : List Tok) : Option Obj :=
  (definedSubtype ts).bind fun d => (some (Obj.subtype d.1 d.2.1)).filter (wf S)

theorem splitIsA_append (a b : Words) (art : String) (ha : "is" ∉ a) (hart : art = "a" ∨ art = "an") :
    splitIsA (a ++ "is" :: art :: b) = some (a, b) := by
  induction a with
  | nil => rcases hart with rfl | rfl <;> simp [splitIsA]
  | cons w ws ih =>
    have hw : w ≠ "is" := fun e => ha (by simp [e])
    have hws : "is" ∉ ws := fun h => ha (by simp [h])
    simp [splitIsA, hw, ih hws]

/-- `Each A is a B that P` defines the subtype A of B by P, where A says no "is". -/
theorem definedSubtype_eq (a b : Words) (art : String) (p : List Tok) (ha : "is" ∉ a)
    (hart : art = "a" ∨ art = "an") (ha0 : a ≠ []) (hb0 : b ≠ []) :
    definedSubtype (.kw .each :: ws (a ++ "is" :: art :: b) ++ .kw .that :: p) = some (a, b, p) := by
  simp [definedSubtype, breakAt_append .that _ p (ws_no_kw _ .that), words_ws, splitIsA_append a b art ha hart,
    ha0, hb0]

/-- What a definition is read as is the well-formed declaration of its subtype. -/
theorem definedSubtypeOf_eq {ts : List Tok} {o : Obj} (h : definedSubtypeOf S ts = some o) :
    ∃ a b body, definedSubtype ts = some (a, b, body) ∧ o = .subtype a b ∧ wf S o = true := by
  unfold definedSubtypeOf at h
  rcases hd : definedSubtype ts with _ | ⟨a, b, body⟩
  · simp [hd] at h
  · rw [hd, Option.bind_some] at h
    obtain ⟨he, hw⟩ := Option.filter_eq_some_iff.mp h
    cases he
    exact ⟨a, b, body, rfl, rfl, hw⟩

/-! ### Proposition 1 for the admitted families -/

/-- The admitted sentences R: the primary readings of the well-formed objects. -/
def Admitted (r : List Tok) : Prop := ∃ o, wf S o = true ∧ verbalize o = r

theorem parse_defined {r : List Tok} (h : Admitted S r) : (parse S r).isSome := by
  obtain ⟨o, hw, rfl⟩ := h
  simp [parse_verbalize S o hw]

theorem wf_of_parse {r : List Tok} {o : Obj} (h : parse S r = some o) : wf S o = true := by
  unfold parse at h
  split at h
  · split at h
    · simp at h; subst h; assumption
    · simp at h
  · simp at h

/-- The round trip over what parsing yields, as Part A states it (compile is the identity here). -/
theorem roundTrip : RoundTrip (parse S) id verbalize := by
  intro r s hp
  simp [parse_verbalize S s (wf_of_parse S hp)]

/-- Proposition 1 for the admitted families, without NORMA: parse is defined on every admitted sentence and is a
function, and nf = verbalize ∘ parse is idempotent with nf(r) ∼ r. -/
theorem canonicalization {r r' : List Tok} (h : Admitted S r) :
    (parse S r).isSome ∧
    (nf (parse S) id verbalize r = some r' →
      nf (parse S) id verbalize r' = some r' ∧ Equiv (parse S) id r' r) :=
  ⟨parse_defined S h, fun hn => ⟨nf_idem (roundTrip S) hn, nf_equiv (roundTrip S) hn⟩⟩

/-- On an admitted sentence nf is the identity: the primary reading is its own normal form. -/
theorem nf_admitted {r : List Tok} (h : Admitted S r) : nf (parse S) id verbalize r = some r := by
  obtain ⟨o, hw, rfl⟩ := h
  simp [nf, parse_verbalize S o hw]

/-- Distinct well-formed objects have distinct primary readings. -/
theorem verbalize_injective {o o' : Obj} (h : wf S o = true) (h' : wf S o' = true)
    (e : verbalize o = verbalize o') : o = o' := by
  have := parse_verbalize S o h
  rw [e, parse_verbalize S o' h'] at this
  exact (Option.some.inj this).symm

end Families

/-! ## Part C: a segmentation

The reader's segmentation, the precursor's: a reading is split by the vocabulary's declared noun names, the longest
first, on word boundaries, and what lies between them is predicate text (GraphDL's toPredicate over nounListToRegex).
Its condition is local and checkable: at each role the longest declared noun that matches there is that role's noun, and
inside predicate text no declared noun matches. -/

/-- What follows a list of roles is at least as long as the list where each role has text. -/
theorem length_le_restOf (ms : List (Words × Words)) (tl : Words) (hm : ∀ m ∈ ms, m.1 ≠ []) :
    ms.length ≤ (restOf ms tl).length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have h1 := pos_of_ne_nil (hm m (by simp))
    have := ih (fun m' hm' => hm m' (by simp [hm']))
    simp only [restOf, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    omega

/-! ### The precursor's longest-first match of declared nouns -/

section Vocabulary
variable (V : List Words)

/-- The longest declared noun that a word list opens with (nounListToRegex sorts the names longest first). -/
def longest (w : Words) : Option Words :=
  V.foldl (fun best n =>
    if !n.isEmpty && n.isPrefixOf w then
      match best with
      | some b => if b.length < n.length then some n else some b
      | none => some n
    else best) none

/-- Predicate text: no declared noun matches at any of its words, given what follows it. -/
def noMatchIn : Words → Words → Bool
  | [], _ => true
  | x :: t, s => longest V (x :: t ++ s) == none && noMatchIn t s

/-- The roles after a reading's first noun are clean: each text is non-empty and matches no noun, each role's
longest match is its own noun, and the tail matches no noun. -/
def cleanFrom : List (Words × Words) → Words → Bool
  | [], tl => noMatchIn V tl []
  | (t, n) :: ms, tl =>
    !t.isEmpty && noMatchIn V t (n ++ restOf ms tl) && longest V (n ++ restOf ms tl) == some n && cleanFrom ms tl

/-- What precedes the first word a declared noun matches at, and the rest. -/
def textSpan : Words → Words × Words
  | [] => ([], [])
  | x :: xs =>
    match longest V (x :: xs) with
    | some _ => ([], x :: xs)
    | none => let r := textSpan xs; (x :: r.1, r.2)

def segsV : Nat → Words → List (Words × Words) × Words
  | 0, w => ([], w)
  | f + 1, w =>
    let (t, rest) := textSpan V w
    match longest V rest with
    | none => ([], t ++ rest)
    | some n =>
      let r := segsV f (rest.drop n.length)
      ((t, n) :: r.1, r.2)

def nounSplitV (w : Words) : Words × Words :=
  match longest V w with
  | some n => (n, w.drop n.length)
  | none => ([], w)

def readingOfV (w : Words) : Option Reading :=
  match longest V w with
  | none => none
  | some h =>
    let r := segsV V w.length (w.drop h.length)
    some ⟨h, r.1, r.2⟩

theorem foldl_keep (w : Words) (l : List Words) (h : ∀ n ∈ l, (!n.isEmpty && n.isPrefixOf w) = false)
    (best : Option Words) :
    l.foldl (fun best n =>
      if !n.isEmpty && n.isPrefixOf w then
        match best with
        | some b => if b.length < n.length then some n else some b
        | none => some n
      else best) best = best := by
  induction l generalizing best with
  | nil => rfl
  | cons n l ih =>
    simp only [List.foldl_cons, h n (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun m hm => h m (by simp [hm])) best

theorem longest_nil : longest V [] = none := by
  unfold longest
  apply foldl_keep
  intro n _
  cases n with
  | nil => simp
  | cons _ _ => simp [List.isPrefixOf]

theorem foldl_ne_nil (w : Words) (l : List Words) (best : Option Words) (hb : ∀ b, best = some b → b ≠ []) :
    ∀ n, l.foldl (fun best n =>
      if !n.isEmpty && n.isPrefixOf w then
        match best with
        | some b => if b.length < n.length then some n else some b
        | none => some n
      else best) best = some n → n ≠ [] := by
  induction l generalizing best with
  | nil => exact hb
  | cons m l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro b e
    by_cases hc : (!m.isEmpty && m.isPrefixOf w) = true
    · simp only [hc, ↓reduceIte] at e
      have hm : m ≠ [] := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        intro z; simp [z] at hc
      cases best with
      | none => simp at e; rw [← e]; exact hm
      | some b0 =>
        simp only at e
        split at e
        · simp at e; rw [← e]; exact hm
        · simp at e; rw [← e]; exact hb b0 rfl
    · have hc' : (!m.isEmpty && m.isPrefixOf w) = false := by
        cases hb' : (!m.isEmpty && m.isPrefixOf w) with
        | false => rfl
        | true => exact absurd hb' hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at e; exact hb b e

theorem longest_ne_nil {w n : Words} (h : longest V w = some n) : n ≠ [] :=
  foldl_ne_nil w V none (by intro b e; cases e) n h

theorem textSpan_clean (t s : Words) (ht : noMatchIn V t s = true) (hs : s = [] ∨ ∃ n, longest V s = some n) :
    textSpan V (t ++ s) = (t, s) := by
  induction t with
  | nil =>
    rcases hs with rfl | ⟨n, hn⟩
    · rfl
    · cases s with
      | nil => rfl
      | cons x xs => simp [textSpan, hn]
  | cons x t ih =>
    simp only [noMatchIn, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.cons_append, textSpan]
    rw [show longest V (x :: (t ++ s)) = none from by simpa using ht.1]
    simp [ih ht.2]

theorem segsV_clean (ms : List (Words × Words)) (tl : Words) (f : Nat) (hf : ms.length + 1 ≤ f)
    (hc : cleanFrom V ms tl = true) : segsV V f (restOf ms tl) = (ms, tl) := by
  induction ms generalizing f with
  | nil =>
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [cleanFrom] at hc
    have h1 : textSpan V (tl ++ []) = (tl, []) := textSpan_clean V tl [] hc (Or.inl rfl)
    simp only [List.append_nil] at h1
    simp [segsV, restOf, h1, longest_nil]
  | cons m ms ih =>
    obtain ⟨t, n⟩ := m
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [cleanFrom, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨_, htx⟩, hn⟩, hms⟩ := hc
    have h1 : textSpan V (t ++ (n ++ restOf ms tl)) = (t, n ++ restOf ms tl) :=
      textSpan_clean V t _ htx (Or.inr ⟨n, hn⟩)
    have e : restOf ((t, n) :: ms) tl = t ++ (n ++ restOf ms tl) := by simp [restOf, List.append_assoc]
    rw [e]
    unfold segsV
    rw [h1]
    simp only [hn, drop_append_length, ih f' (by simp at hf; omega) hms]

theorem length_le_clean (ms : List (Words × Words)) (tl : Words) (hc : cleanFrom V ms tl = true) :
    ms.length ≤ (restOf ms tl).length := by
  apply length_le_restOf
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨t, n⟩ := m
    simp only [cleanFrom, Bool.and_eq_true, Bool.not_eq_true'] at hc
    intro m' hm'
    simp only [List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · intro z
      have zt : t = [] := z
      have := hc.1.1.1
      rw [zt] at this
      simp at this
    · exact ih hc.2 m' hm'

def vocabulary : Segmenter where
  nounSplit := nounSplitV V
  textSplit := textSpan V
  readingOf := readingOfV V
  nounOK n := V.contains n
  pairOK a p := longest V (a ++ p) == some a
  textOK t r := noMatchIn V t r && (longest V r).isSome
  readingOK r := longest V r.words == some r.head && cleanFrom V r.mids r.tail
  pair_split a p h := by
    simp only [beq_iff_eq] at h
    simp [nounSplitV, h]
  text_split t r h := by
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    exact textSpan_clean V t r h.1 (Or.inr h.2)
  pair_text a p h := by
    simp only [beq_iff_eq] at h
    simpa using textSpan_clean V [] (a ++ p) rfl (Or.inr ⟨a, h⟩)
  reading_split r h := by
    obtain ⟨hd, ms, tl⟩ := r
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hh, hc⟩ := h
    rw [words_eq] at hh ⊢
    have hlen : ms.length + 1 ≤ (hd ++ restOf ms tl).length := by
      have h1 := length_le_clean V ms tl hc
      have h2 := pos_of_ne_nil (longest_ne_nil V hh)
      simp only [List.length_append]
      omega
    simp only [readingOfV, hh, drop_append_length, segsV_clean V ms tl _ hlen hc]

end Vocabulary

/-! ## Part D: alternate readings verbalize back to one fact type

A fact type is read in any of its readings ("Person drives Car", "Car is driven by Person"), and every reading must
parse back to that fact type, not to a fact type of its own. A reading is a template: the order in which it visits
the fact type's roles, and its predicate text between them and after the last. Rendered, it is a reading whose nouns
are those roles' players in that order. A sentence is parsed by its segmentation and then looked up among every
reading of every declared fact type, which answers the fact type and the reading. NORMA's condition makes the lookup
a function: no two readings of the schema, of one fact type or of two, render alike. -/

/-- A reading of a fact type: the roles it visits, in its order (indices into the fact type's players), the text
before each role after the first, and the text after the last. -/
structure Template where
  order : List Nat
  texts : List Words
  tail : Words
deriving DecidableEq, Repr

structure FactType where
  name : String
  players : List Words
  readings : List Template
deriving DecidableEq, Repr

def FactType.player (F : FactType) (i : Nat) : Words := F.players.getD i []

/-- A template rendered: its roles' players in its order, with its texts between them. -/
def render (F : FactType) (R : Template) : Reading :=
  ⟨F.player (R.order.headD 0), R.texts.zip (R.order.tail.map F.player), R.tail⟩

/-- Each item with its index from n. -/
def withIdx : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, n => (n, x) :: withIdx xs (n + 1)

/-- Every reading of every fact type: its rendering, and the fact type's name and the reading's index. -/
def entries (sch : List FactType) : List (Reading × (String × Nat)) :=
  sch.flatMap fun F => (withIdx F.readings 0).map fun p => (render F p.2, (F.name, p.1))

/-- The value a key is held with. -/
def lookup [DecidableEq κ] : List (κ × ν) → κ → Option ν
  | [], _ => none
  | (k, v) :: rest, k' => if k = k' then some v else lookup rest k'

theorem lookup_of_mem [DecidableEq κ] (l : List (κ × ν)) (hn : (l.map Prod.fst).Nodup) {k : κ} {v : ν}
    (h : (k, v) ∈ l) : lookup l k = some v := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
    obtain ⟨k', v'⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [lookup]
    · have hk : k' ≠ k := fun e => hn.1 ⟨(k, v), h, by simp [e]⟩
      simp [lookup, hk, ih hn.2 h]

theorem mem_withIdx (l : List α) (n i : Nat) (hi : i < l.length) : (n + i, l[i]) ∈ withIdx l n := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [withIdx]
    | succ i =>
      have := ih (n + 1) i (by simp at hi; omega)
      simp only [withIdx, List.mem_cons]
      right
      have e : n + 1 + i = n + (i + 1) := by omega
      rw [e] at this
      simpa using this

theorem mem_entries (sch : List FactType) (F : FactType) (hF : F ∈ sch) (i : Nat) (hi : i < F.readings.length) :
    (render F F.readings[i], (F.name, i)) ∈ entries sch := by
  simp only [entries, List.mem_flatMap, List.mem_map]
  refine ⟨F, hF, (i, F.readings[i]), ?_, rfl⟩
  simpa using mem_withIdx F.readings 0 i hi

section Alternate
variable (S : Segmenter) (sch : List FactType)

/-- A sentence's fact type and the reading it was said in. -/
def parseFT (w : Words) : Option (String × Nat) := do
  let r ← S.readingOf w
  lookup (entries sch) r

/-- A fact type said in its primary reading, its first. -/
def primary (name : String) : Words :=
  match sch.find? (·.name = name) with
  | some F => match F.readings with
    | R :: _ => (render F R).words
    | [] => []
  | none => []

/-- The schema's readings are well formed: every reading renders to a reading the segmentation reads back, no two
readings of the schema render alike, no two fact types share a name, and every fact type has a reading. -/
def wfSchema : Prop :=
  (∀ F ∈ sch, ∀ R ∈ F.readings, S.readingOK (render F R) = true) ∧
  ((entries sch).map Prod.fst).Nodup ∧ (sch.map FactType.name).Nodup ∧ (∀ F ∈ sch, F.readings ≠ [])

/-- Each reading of each fact type parses back to that fact type and that reading. -/
theorem parseFT_reading (h : wfSchema S sch) (F : FactType) (hF : F ∈ sch) (i : Nat) (hi : i < F.readings.length) :
    parseFT S sch (render F F.readings[i]).words = some (F.name, i) := by
  have hr := S.reading_split _ (h.1 F hF _ (List.getElem_mem hi))
  simp [parseFT, hr, lookup_of_mem _ h.2.1 (mem_entries sch F hF i hi)]

/-- Any two readings of one fact type are said of the same fact type: equivalent under compile, which keeps the
fact type and forgets the reading. -/
theorem readings_equiv (h : wfSchema S sch) (F : FactType) (hF : F ∈ sch) (i j : Nat) (hi : i < F.readings.length)
    (hj : j < F.readings.length) :
    Equiv (parseFT S sch) Prod.fst (render F F.readings[i]).words (render F F.readings[j]).words := by
  unfold Equiv
  rw [parseFT_reading S sch h F hF i hi, parseFT_reading S sch h F hF j hj]
  rfl

theorem find_name (hn : (sch.map FactType.name).Nodup) (F : FactType) (hF : F ∈ sch) :
    sch.find? (·.name = F.name) = some F := by
  induction sch with
  | nil => simp at hF
  | cons G rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at hF
    rcases hF with rfl | hF
    · simp
    · have hG : G.name ≠ F.name := fun e => hn.1 ⟨F, hF, e.symm⟩
      simp [hG, ih hn.2 hF]

theorem primary_eq (h : wfSchema S sch) (F : FactType) (hF : F ∈ sch) :
    ∃ R rest, F.readings = R :: rest ∧ primary sch F.name = (render F R).words := by
  have hne := h.2.2.2 F hF
  obtain ⟨R, rest, e⟩ : ∃ R rest, F.readings = R :: rest := by
    cases hr : F.readings with
    | nil => exact absurd hr hne
    | cons R rest => exact ⟨R, rest, rfl⟩
  refine ⟨R, rest, e, ?_⟩
  simp [primary, find_name sch h.2.2.1 F hF, e]

/-- The round trip over what parsing yields, as Part A states it: compile keeps the fact type, and verbalize says it
in its primary reading. -/
theorem roundTripFT (h : wfSchema S sch) : RoundTrip (parseFT S sch) Prod.fst (primary sch) := by
  intro w s hp
  simp only [parseFT] at hp
  cases hr : S.readingOf w with
  | none => simp [hr] at hp
  | some r =>
    simp only [hr] at hp
    -- what was found is an entry of the schema, so its fact type is declared
    have hmem : ∃ F ∈ sch, s.1 = F.name := by
      have hl : ∀ (l : List (Reading × (String × Nat))) k v, lookup l k = some v → (k, v) ∈ l := by
        intro l k v hl
        induction l with
        | nil => simp [lookup] at hl
        | cons e rest ih =>
          obtain ⟨k', v'⟩ := e
          simp only [lookup] at hl
          split at hl
          · simp at hl; subst hl; rename_i hk; simp [hk]
          · exact List.mem_cons_of_mem _ (ih hl)
      have he := hl _ _ _ hp
      simp only [entries, List.mem_flatMap, List.mem_map] at he
      obtain ⟨F, hF, p, _, hpe⟩ := he
      exact ⟨F, hF, by simp only [Prod.mk.injEq] at hpe; rw [← hpe.2]⟩
    obtain ⟨F, hF, hs⟩ := hmem
    obtain ⟨R, rest, e, hpr⟩ := primary_eq S sch h F hF
    have h0 : 0 < F.readings.length := by rw [e]; simp
    have hpf := parseFT_reading S sch h F hF 0 h0
    have e0 : F.readings[0] = R := by simp [e]
    rw [e0] at hpf
    rw [hs, hpr, hpf]
    rfl

/-- nf sends every reading of a fact type to the fact type's primary reading. -/
theorem nf_reading (h : wfSchema S sch) (F : FactType) (hF : F ∈ sch) (i : Nat) (hi : i < F.readings.length) :
    nf (parseFT S sch) Prod.fst (primary sch) (render F F.readings[i]).words = some (primary sch F.name) := by
  simp [nf, parseFT_reading S sch h F hF i hi]

/-- A reading's nouns are its roles' players, each in the place its order gives: so the roles a sentence fills are
the fact type's, whichever reading said them. -/
theorem render_nouns (F : FactType) (R : Template) (hlen : R.texts.length = R.order.tail.length) :
    (render F R).head = F.player (R.order.headD 0) ∧
      (render F R).mids.map Prod.snd = R.order.tail.map F.player := by
  refine ⟨rfl, ?_⟩
  simp only [render]
  rw [List.map_snd_zip]
  simp [hlen]

end Alternate

/-! ### Example: one fact type read two ways, another read one way -/

section AlternateExample

def cars : List Words := [["Person"], ["Car"], ["Suite", "Run"], ["Suite"]]

/-- Person drives Car, and Car is driven by Person: one fact type, its roles visited in two orders. -/
def drives : FactType :=
  ⟨"PersonDrivesCar", [["Person"], ["Car"]],
   [⟨[0, 1], [["drives"]], []⟩, ⟨[1, 0], [["is", "driven", "by"]], []⟩]⟩

/-- Suite Run is of Suite, and Suite has Suite Run. -/
def isOfFT : FactType :=
  ⟨"SuiteRunIsOfSuite", [["Suite", "Run"], ["Suite"]],
   [⟨[0, 1], [["is", "of"]], []⟩, ⟨[1, 0], [["has"]], []⟩]⟩

def schema0 : List FactType := [drives, isOfFT]

/-- The schema meets the condition: every reading reads back, and no two readings render alike. -/
example : wfSchema (vocabulary cars) schema0 := by unfold wfSchema; decide

example : (render drives drives.readings[1]).words = ["Car", "is", "driven", "by", "Person"] := by decide
example : parseFT (vocabulary cars) schema0 ["Person", "drives", "Car"] = some ("PersonDrivesCar", 0) := by decide
example : parseFT (vocabulary cars) schema0 ["Car", "is", "driven", "by", "Person"] = some ("PersonDrivesCar", 1) := by
  decide
example : parseFT (vocabulary cars) schema0 ["Suite", "has", "Suite", "Run"] = some ("SuiteRunIsOfSuite", 1) := by
  decide
/-- The passive reading's normal form is the fact type's primary reading. -/
example : nf (parseFT (vocabulary cars) schema0) Prod.fst (primary schema0) ["Car", "is", "driven", "by", "Person"] =
    some ["Person", "drives", "Car"] := by decide
/-- A reading no fact type has is no fact type's. -/
example : parseFT (vocabulary cars) schema0 ["Car", "drives", "Person"] = none := by decide

end AlternateExample

/-! ## Examples: sentences of each family, through the precursor's segmentation

The vocabulary declares both Suite and Suite Run, so a reading that opens with Suite Run is told from one that opens
with Suite only by the longest match. -/

section Examples

def hv : List Words :=
  [["Suite"], ["Suite", "Run"], ["Lambda", "Host"], ["Commit"], ["Quantity"], ["Order"], ["Line", "Item"], ["Job"],
   ["Severity"], ["Party"], ["Individual"], ["Organization"], ["Loader", "Run"], ["Value", "Range"], ["Bound"],
   ["Object", "Type"], ["Permission"], ["User"]]

def plainReading (head : Words) (mids : List (Words × Words)) (tail : Words) : BReading :=
  ⟨head, mids.map (fun m => (m.1, [], m.2)), tail⟩

/-- Suite Run is of Suite. -/
def isOf : Obj := .factType (plainReading ["Suite", "Run"] [(["is", "of"], ["Suite"])] []) false
/-- Suite Run answered Quantity as expected. -/
def answered : Obj := .factType (plainReading ["Suite", "Run"] [(["answered"], ["Quantity"])] ["as", "expected"]) false
/-- Commit is verified. * -/
def verified : Obj := .factType (plainReading ["Commit"] [] ["is", "verified"]) true
/-- Lambda Host holds Suite at Commit. * -/
def holdsAt : Obj :=
  .factType (plainReading ["Lambda", "Host"] [(["holds"], ["Suite"]), (["at"], ["Commit"])] []) true
/-- Each Suite Run is of exactly one Suite. -/
def exactlyOne : Obj := .quantified .exactlyOne ["Suite", "Run"] ["is", "of"] [] ["Suite"] []
/-- Suite Run(.id) is an entity type. -/
def suiteRun : Obj := .entityType ["Suite", "Run"] "id"
/-- Value Range has lower- Bound. -/
def lowerBound : Obj := .factType ⟨["Value", "Range"], [(["has"], ["lower"], ["Bound"])], []⟩ false
/-- Each Order has at least 2 and at most 5 Line Item. -/
def lineItems : Obj := .quantified (.between 2 5) ["Order"] ["has"] [] ["Line", "Item"] []
/-- Each Value Range has at most one lower Bound: a uniqueness on lowerBound's first role, the quantifier said
before its second, whose adjective is said bare. -/
def lowerUnique : Obj := .quantified .atMostOne ["Value", "Range"] ["has"] ["lower"] ["Bound"] []
/-- Job blocks Job is irreflexive. -/
def blocks : Obj := .ring .irreflexive (plainReading ["Job"] [(["blocks"], ["Job"])] [])
/-- The possible values of Severity are 'error', 'warning', 'info'. -/
def severity : Obj := .values ["Severity"] ["error", "warning", "info"]
/-- {Individual, Organization} are mutually exclusive subtypes of Party. -/
def party : Obj := .exclusiveSubtypes [["Individual"], ["Organization"]] ["Party"]
/-- For each Loader Run, at most one of the following holds: that Loader Run is a dry run; that Loader Run asks to
record sightings. -/
def loaderRun : Obj :=
  .choice .atMostOne ["Loader", "Run"] [["is", "a", "dry", "run"], ["asks", "to", "record", "sightings"]]
/-- Each Object Type, Permission combination occurs at most once in the population of Object Type has Permission. -/
def permission : Obj :=
  .combination [["Object", "Type"], ["Permission"]] (plainReading ["Object", "Type"] [(["has"], ["Permission"])] [])
/-- User belongs to Organization if User administers Organization; said also "If some User administers some
Organization then that User belongs to that Organization". -/
def administers : Obj :=
  .rule false (plainReading ["User"] [(["belongs", "to"], ["Organization"])] [])
    [(false, plainReading ["User"] [(["administers"], ["Organization"])] [])]
/-- User administers Organization if and only if User manages Organization. -/
def manages : Obj :=
  .rule true (plainReading ["User"] [(["administers"], ["Organization"])] [])
    [(false, plainReading ["User"] [(["manages"], ["Organization"])] [])]
/-- Commit is verified if and only if Commit is checked and it is not true that Commit falls short. -/
def verifiedRule : Obj :=
  .rule true (plainReading ["Commit"] [] ["is", "verified"])
    [(false, plainReading ["Commit"] [] ["is", "checked"]), (true, plainReading ["Commit"] [] ["falls", "short"])]
/-- It is obligatory that each Suite Run is of exactly one Suite. -/
def obliged : Obj := .deontic .obligatory exactlyOne

example : parse (vocabulary hv) (verbalize isOf) = some isOf := by decide
example : parse (vocabulary hv) (verbalize answered) = some answered := by decide
example : parse (vocabulary hv) (verbalize verified) = some verified := by decide
example : parse (vocabulary hv) (verbalize holdsAt) = some holdsAt := by decide
example : parse (vocabulary hv) (verbalize exactlyOne) = some exactlyOne := by decide
example : parse (vocabulary hv) (verbalize suiteRun) = some suiteRun := by decide
example : parse (vocabulary hv) (verbalize lowerBound) = some lowerBound := by decide
example : parse (vocabulary hv) (verbalize lineItems) = some lineItems := by decide
example : parse (vocabulary hv) (verbalize lowerUnique) = some lowerUnique := by decide
/-- Said with its hyphen, the adjective is read bare: the sentence parses to the same object, which nf says bare. -/
example : parse (vocabulary hv) [.kw .each, .word "Value", .word "Range", .word "has", .kw (.quant .atMostOne),
    .word "lower", .word "-", .word "Bound"] = some lowerUnique := by decide
example : parse (vocabulary hv) (verbalize blocks) = some blocks := by decide
example : parse (vocabulary hv) (verbalize severity) = some severity := by decide
example : parse (vocabulary hv) (verbalize party) = some party := by decide
example : parse (vocabulary hv) (verbalize loaderRun) = some loaderRun := by decide
example : parse (vocabulary hv) (verbalize permission) = some permission := by decide
example : parse (vocabulary hv) (verbalize administers) = some administers := by decide
example : parse (vocabulary hv) (verbalize manages) = some manages := by decide
example : parse (vocabulary hv) (verbalize verifiedRule) = some verifiedRule := by decide
/-- The subset form of the same rule parses to the same object, and its normal form is the rule's primary wording. -/
example : parse (vocabulary hv) (subsetForm ["User"] ["administers"] ["Organization"] ["belongs", "to"]) =
    some administers := by decide
example : nf (parse (vocabulary hv)) id verbalize
    (subsetForm ["User"] ["administers"] ["Organization"] ["belongs", "to"]) =
    some (verbalize administers) := by decide
example : parse (vocabulary hv) (verbalize obliged) = some obliged := by decide

/-- The bound adjective is said with its hyphen: Value Range has lower - Bound, the lexer's split of "lower-". -/
example : (verbalize lowerBound) =
    [.word "Value", .word "Range", .word "has", .word "lower", .word "-", .word "Bound"] := by decide

/-- A quantifier names the role bare: Each Value Range has at most one lower Bound. -/
example : (verbalize lowerUnique) =
    [.kw .each, .word "Value", .word "Range", .word "has", .kw (.quant .atMostOne), .word "lower", .word "Bound"] := by
  decide

/-- Where the condition fails: with a noun Suite Run declared, a reading whose text after Suite opens with the word
Run, "Suite Run count is Quantity" read as Suite + "Run count is", is not well formed, since the longest match at its
first role is Suite Run, not Suite; the parser reads it as Suite Run + "count is", a different reading, which is why
the round trip needs the condition. -/
def runCount : Obj := .factType (plainReading ["Suite"] [(["Run", "count", "is"], ["Quantity"])] []) false

example : wf (vocabulary hv) runCount = false := by decide
example : parse (vocabulary hv) (verbalize runCount) =
    some (.factType (plainReading ["Suite", "Run"] [(["count", "is"], ["Quantity"])] []) false) := by decide

end Examples

end Verbalization
