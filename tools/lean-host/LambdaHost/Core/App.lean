import LambdaHost.Core.Readings
import LambdaHost.Core.Represent
import LambdaHost.Core.Controls
/-
AN APPLICATION IS GENERATED FROM FACTS. The central theorem, app_from_facts, and the statements of the paper's results
it gathers.

A schema is facts: a population of the metaschema's fact types (describeC) is read by readC?, which accepts it as a
schema only where it holds facts of those fact types alone, each holding what that schema's description holds, and the
schema is well formed; and every well-formed schema's description is accepted as that schema (SchemaIsFacts). Readings
are facts too: the sentences the parser reads are written as the metaschema's facts, and that population is accepted as
their schema (ReadingsCanonical). The app is what an accepted schema compiles to: forms of the core (Core.Form) as
lambda objects (Form.toV, which Core.Emit writes as text), run by lambda's own mu over lambda/base's definitions
(Algebra.Den over coreTable); that the text reads back as those objects, and that the other hosts evaluate as the mu
does, is held by generated tests (Core.Emit), not proved. What the app answers is stated of the mu's answer: create
(Theorem 1, Corollaries 5 and 6, and the commit Theorem 2 starts from), validation, each component of the representation
and what a rule derives (Proposition 3), and a rate limit and a transformation (Corollary 4). The rest is stated of the
specifications those answers are proved equal to: Lemma 1 of the rounds and the closure (iterSpec, closeSpec), and
Corollary 4's authorization and who may read of what a rule derives and of the grants (Join.derive, mayRead, linksSpec).
Proposition 1 is stated of the reader as LambdaHost.Verbalization models it, and Theorem 2's links are
LambdaHost.Admissibility's, read off the population the app commits. Nothing of the app is given but facts.

The paper's results, in its order:
  Proposition 1 (Canonicalization of admitted readings): ReadingsCanonical.
  Lemma 1 (Finiteness): DerivationFinite.
  Theorem 1 (State-transfer semantics): StateTransfer.
  Theorem 2 (Generated-control representation), its transition controls: TransitionControls.
  Proposition 3 (Derivability): RepresentationDerived.
  Corollary 4 (Application-policy representability): PolicyRepresentable.
  Corollary 5 (Subscription representation): SubscriptionRepresented.
  Corollary 6 (Closure under admitted extension): ExtensionClosed.

The schemas the core compiles are those of binary fact types, uniqueness and mandatory constraints, and derivation
rules, each a join of said and denied legs and comparisons between values that derives a binary fact type (Core.Readings
says which sentences give them). Of Lemma 1, that the rounds from its bound on, and closing, reach a set a round leaves
as it is, and that this set lies below every such set above the population that holds, of each fact type a rule denies,
only the population's facts, is stated whatever the rules deny. That it is one of those sets itself, and so the least,
is stated where every denied leg's fact type is one no rule derives (Join.DeniedFixed): so it is in every schema
sentences give (schemaOf keeps no rule that would deny one), while an accepted schema population may hold such a rule,
and then the set is shown to lie below every such set but not to be one.

What is stated here of a result is not always all of it. The paper's create also returns the representation; the core's
create answers the population it commits and the verdict, and the representation is Proposition 3's form run over that
population (Corollary 5). Theorem 2 is stated of the transition controls, Definition 8 (i); the relational controls,
Definition 8 (ii), and the two together are proved over Admissibility's own model (navLinks_iff_adm, allLinks_iff_adm),
and the links the representation shows (Proposition 3) are, where the caller may read, the fact types of the facts that
mention the entity (Core.linksSpec). Corollary 4's authentication assertion is not stated: the forms take the caller as
given. Proposition 2, Corollaries 1, 2, 3 and 7 and Proposition 4 are proved over models of their own
(LambdaHost.Admissibility, LambdaHost.Finiteness, LambdaHost.Tenancy, LambdaHost.Boundary) and are not stated here.
-/
namespace Core
open Mu Algebra
open Verbalization (Segmenter)

/-! ## The paper's results, stated of an app generated from facts -/

/-- A schema is facts. A population accepted as a schema S holds facts of the metaschema's fact types only, each fact
type holding what S's description holds, and S is well formed; and every well-formed schema's description is accepted
as that schema, so no app of a well-formed schema is out of reach of facts. -/
def SchemaIsFacts : Prop :=
  (∀ (Q : List Fact) (S : CSchema), readC? Q = some S →
    (∀ f ∈ Q, f.1 ∈ metaFTs) ∧ (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) ∧ WF S) ∧
  ∀ S : CSchema, WF S → readC? (describeC S) = some S

/-- Proposition 1 (Canonicalization of admitted readings), under a segmentation Sg that splits a well-formed reading
back into its nouns and its predicate text and a noun followed by text back into the two (Segmenter's reading_split and
pair_split). That is this proof's hypothesis: the paper's name condition, the lexical condition of Definition 4, is what
lets a lexer make each keyword phrase one token, and the lexer is not modelled here, a sentence being a list of tokens.
Every admitted sentence (the primary reading of a well-formed object) parses, and nf, verbalize after parse, is the
identity on it; wherever nf is defined it is idempotent, with nf(r) equivalent to r; and distinct well-formed objects
have distinct primary readings. A fact type is said in any of its readings: in a schema whose readings each render to a
reading the segmentation reads back, no two alike, and whose fact types have distinct names and each a reading
(wfSchema), every reading parses to its fact type, any two readings of one fact type are equivalent, nf sends each to
the fact type's primary reading, and the round trip holds over them; and a reading whose template has a text after each
role but the first names its roles' players in its order (render_nouns). A well-formed binary rule "a q b if a p b",
said in the subset wording, is equivalent to its primary wording, where the segmentation splits a p and a q back
(pairOK). The core places a fact said in an alternate reading in the primary's order: the values said name exactly one
fact of the fact type, and saying that fact in the alternate gives them back. The executable a sentence denotes is the
app its schema compiles to: sentences parsed are read again from their primary readings as the same objects; and the
schema any objects give (schemaOf, which keeps of the rules only those that deny no fact type a rule derives) is written
as a schema population accepted as that schema, so the results below hold of the app it compiles to. -/
def ReadingsCanonical (Sg : Segmenter) : Prop :=
  (∀ r : List Verbalization.Tok, Verbalization.Admitted Sg r →
    (Verbalization.parse Sg r).isSome ∧
      Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r = some r) ∧
  (∀ r r' : List Verbalization.Tok,
    Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r = some r' →
      Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r' = some r' ∧
        Verbalization.Equiv (Verbalization.parse Sg) id r' r) ∧
  (∀ o o' : Verbalization.Obj, Verbalization.wf Sg o = true → Verbalization.wf Sg o' = true →
    Verbalization.verbalize o = Verbalization.verbalize o' → o = o') ∧
  (∀ sch : List Verbalization.FactType, Verbalization.wfSchema Sg sch →
    Verbalization.RoundTrip (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.primary sch) ∧
    ∀ F ∈ sch, ∀ (i j : Nat) (hi : i < F.readings.length) (hj : j < F.readings.length),
      Verbalization.parseFT Sg sch (Verbalization.render F F.readings[i]).words = some (F.name, i) ∧
      Verbalization.Equiv (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.render F F.readings[i]).words
        (Verbalization.render F F.readings[j]).words ∧
      Verbalization.nf (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.primary sch)
        (Verbalization.render F F.readings[i]).words = some (Verbalization.primary sch F.name)) ∧
  (∀ (F : Verbalization.FactType) (R : Verbalization.Template), R.texts.length = R.order.tail.length →
    (Verbalization.render F R).head = F.player (R.order.headD 0) ∧
      (Verbalization.render F R).mids.map Prod.snd = R.order.tail.map F.player) ∧
  (∀ a p b q : Verbalization.Words, Sg.pairOK a p = true → Sg.pairOK a q = true →
    Verbalization.wf Sg (.rule false (Verbalization.bin a q b) [(false, Verbalization.bin a p b)]) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.subsetForm a p b q)
      (Verbalization.verbalize (.rule false (Verbalization.bin a q b) [(false, Verbalization.bin a p b)]))) ∧
  (∀ (prim alt : Verbalization.BReading) (p q : List Nat), Join.permOf prim alt = some (p, q) →
    ∀ (β : Type) [Inhabited β] (vs : List β), vs.length = (Join.nounsOf prim).length →
      Join.toAlt p (Join.toPrim q vs) = vs ∧ (Join.toPrim q vs).length = (Join.nounsOf prim).length ∧
        ∀ f : List β, f.length = (Join.nounsOf prim).length → Join.toAlt p f = vs → f = Join.toPrim q vs) ∧
  (∀ (ts : List (List Verbalization.Tok)) (objs : List Verbalization.Obj),
    ts.mapM (Verbalization.parse Sg) = some objs →
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse Sg) = some objs) ∧
  ∀ objs : List Verbalization.Obj,
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) ∧ Join.DeniedFixed (schemaOf objs).rules

/-- Lemma 1 (Finiteness), for the schema's rules over any population P. Every rule derives a binary fact type, so where
P's facts of some fact types are pairs, so are those of every round and of closing. Every number n of rounds derives a
set above P that lies below every set above P that a round leaves as it is and that holds, of each fact type a rule
denies, only P's facts; and from the bound the lemma counts from P's facts on (rounds), a round adds nothing to it.
Closing, rounds until one adds nothing (closeSpec), is above P, a round adds nothing to it, and it lies below every such
set; from the bound on it holds exactly the facts the rounds derive; and where no rule derives a fact type a rule denies
(Join.DeniedFixed) it is one of those sets itself, so the least: Lemma 1's stratified least model of the rules above P,
each fact type they deny holding P's facts. -/
def DerivationFinite (S : CSchema) : Prop :=
  ∀ P : List Fact,
    (∀ B : List String, BinOn B P → (∀ n, BinOn B (iterSpec S.rules n P)) ∧ BinOn B (closeSpec S.rules P)) ∧
    (∀ n, Finiteness.Sub P (iterSpec S.rules n P) ∧
      (∀ Q, Finiteness.Sub P Q → Join.DeniedIn S.rules P Q → Finiteness.Sub (stepSpec S.rules Q) Q →
        Finiteness.Sub (iterSpec S.rules n P) Q) ∧
      (rounds S.rules P ≤ n → Finiteness.Sub (stepSpec S.rules (iterSpec S.rules n P)) (iterSpec S.rules n P))) ∧
    Finiteness.Sub P (closeSpec S.rules P) ∧
    Finiteness.Sub (stepSpec S.rules (closeSpec S.rules P)) (closeSpec S.rules P) ∧
    (∀ Q, Finiteness.Sub P Q → Join.DeniedIn S.rules P Q → Finiteness.Sub (stepSpec S.rules Q) Q →
      Finiteness.Sub (closeSpec S.rules P) Q) ∧
    (Join.DeniedFixed S.rules → Join.DeniedIn S.rules P (closeSpec S.rules P)) ∧
    ∀ n, rounds S.rules P ≤ n → Same (closeSpec S.rules P) (iterSpec S.rules n P)

/-- Theorem 1 (State-transfer semantics), over a population P and an input I whose facts of each fact type the schema
constrains are pairs. The command the schema compiles to, run by lambda's own mu, answers create: the population the
rules derive from P and I with T where it validates, and P as it was with F otherwise; so for n rounds of the rules,
and so closing with lambda's WHILE, which validates exactly where n rounds do from Lemma 1's bound on. The core's
create answers no representation: Proposition 3's form over the population it commits is Corollary 5's
(SubscriptionRepresented). Validation is the mu's answer too, and a population is valid exactly where no uniqueness or
mandatory constraint has a violation. -/
def StateTransfer (reg : Reg) (S : CSchema) : Prop :=
  (∀ (n : Nat) (P I : List Fact), BinOn S.binFTs (P ++ I) →
    Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec S n P I).toV ∧
      createSpec S n P I = (if validSpec S (iterSpec S.rules n (P ++ I)) then
        Obj.q [popObj (iterSpec S.rules n (P ++ I)), T] else Obj.q [popObj P, F])) ∧
  (∀ (P I : List Fact), BinOn S.binFTs (P ++ I) →
    Den coreTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV ∧
      createWSpec S P I = (if validSpec S (closeSpec S.rules (P ++ I)) then
        Obj.q [popObj (closeSpec S.rules (P ++ I)), T] else Obj.q [popObj P, F]) ∧
      ∀ n, rounds S.rules (P ++ I) ≤ n →
        validSpec S (closeSpec S.rules (P ++ I)) = validSpec S (iterSpec S.rules n (P ++ I))) ∧
  (∀ P : List Fact, BinOn S.binFTs P →
    Den coreTable reg (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV) ∧
  ∀ P : List Fact, validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = []

/-- Theorem 2 (Generated-control representation), for the transition controls (Definition 8 (i)), of an app whose schema
declares the uniqueness of an instance's status, of a transition's event and of its target, whether or not it declares a
user (du; the engine reads it as whether M holds a designation), over a population P and an input I whose facts of the
instance-of fact type and of each fact type the schema constrains are pairs, where the population M the rules derive
from them validates. Then the mu's create over P and I commits M; each status fact is the entity's status; each
transition defined in the machine with a source, an event and a target is read whole, labelled by its event; every link
is an event M holds for a transition of the machine, none is readOp where M holds no event so named, and a link is
offered only for an entity of a type the machine is for; the entities held are exactly those with a status and a type
the machine is for, and where at most one of an entity's types has a machine, the machine is for it exactly where it is
for that type; no grant is of the empty caller; where no rule derives the designation fact type or a fact type the
population and the input designate (GrantsAsserted), M's grants are theirs; for every caller, the links for an entity
are exactly the operationally admissible labels and exactly the commands that commit and fire when it enters them on M;
and navigation (navigate, so defined) offers a caller who may read those links, and one who may not, nothing. -/
def TransitionControls (reg : Reg) (S : CSchema) : Prop :=
  ∀ (n : Nat) (P I : List Fact) (N : Machine) (du : Bool), BinOn (N.instOf :: S.binFTs) (P ++ I) →
    (N.status, [0]) ∈ S.ucs → (N.event, [0]) ∈ S.ucs → (N.to, [0]) ∈ S.ucs →
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      (∀ e s, (N.status, [e, s]) ∈ M → (admPop N M).status e = some s) ∧
      (∀ t ev s s', (N.defined, [t, N.smd]) ∈ M → (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M →
        (N.to, [t, s']) ∈ M → (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        (∃ x, (N.defined, [x, N.smd]) ∈ M ∧ (N.event, [x, l]) ∈ M) ∧
        ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e, e ∈ (admPop N M).holds ↔
        (∃ s, (N.status, [e, s]) ∈ M) ∧ ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e ty, OneMachineType N M e → (N.instOf, [e, ty]) ∈ M → HasMachine N M ty →
        (ofMachine N M e = true ↔ (N.forType, [N.smd, ty]) ∈ M)) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
      (GrantsAsserted S.rules (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) ∧
      (∀ c e, mayRead c M = true →
        navigate N du M c e = Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      (∀ c e, mayRead c M = false → navigate N du M c e = [])

/-- Proposition 3 (Derivability). Every component of an entity's representation for a caller (the facts that mention it,
the population after n rounds of the rules, each uniqueness and mandatory violation, and the caller's links, which are
the representation's navigation: where the caller may read, the fact types of the facts that mention the entity; the
transition links are TransitionControls') is the mu's answer for one form of the schema, n, the entity and the caller,
the same form over every population whose facts of the designation fact type and of each fact type the schema constrains
are pairs (reprFTs); and the facts each rule derives are the mu's answer for the rule's form over every population. -/
def RepresentationDerived (reg : Reg) (S : CSchema) : Prop :=
  (∀ (n : Nat) (e c : String) (M : List Fact), BinOn S.reprFTs M →
    Den coreTable reg (reprF S n e c).toV (popObj M).toV = some (reprSpec S n e c M).toV) ∧
  ∀ r ∈ S.rules, ∀ M : List Fact,
    Den coreTable reg (JoinForm.compileJR r).toV (popObj M).toV = some (Obj.q ((Join.derive M r).map Fact.obj)).toV

/-- Corollary 4 (Application-policy representability): authorization, validation, rate limits and transformations. An
authorization is a rule: what it derives is exactly its consequent under each assignment that satisfies its legs and its
comparisons, where every leg is said and every variable of the consequent and of a comparison occurs in a leg
(Join.Positive, Join.Safe), and lies within a round's facts. Who may read is facts: a caller who may not read has no
link; where the population designates no authorization fact type every caller has every mentioning fact's type as a
link; the engine, which reads the first designation, reads who may read and the grants as these do where every
designation designates what the first does, and the grants as the same list where there is at most one; and where no
rule derives the designation fact type or a fact type the population designates (GrantsAsserted), the rules leave the
designation, the grants and who may read as the population has them. Validation is Theorem 1's (StateTransfer). A rate
limit over a caller's requests in a window, over a population whose request facts are pairs, is the mu's answer for a
form: whether the caller's requests in the window number more than k; and where no rule derives the request fact type,
the requests counted after any number of rounds are those of the population the rounds start from, distinct where it
holds none twice. A transformation of the representation, over a population whose facts of the designation fact type and
of each fact type the schema constrains are pairs, by a form that applies no dedup and answers on the representation, is
the mu's answer for that form composed with the representation's. -/
def PolicyRepresentable (reg : Reg) (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, ∀ M : List Fact,
    (Join.Positive r → Join.Safe r → ∀ f, f ∈ Join.derive M r ↔
      ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ M) ∧
        (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
        f = (r.head, r.out.map (Join.ev σ))) ∧
    Finiteness.Sub (Join.derive M r) (stepSpec S.rules M)) ∧
  (∀ (c : String) (M : List Fact) (e : String), mayRead c M = false → linksSpec c M e = []) ∧
  (∀ (c : String) (M : List Fact) (e : String), designRows M = [] →
    linksSpec c M e = (mentioning M e).map (·.1)) ∧
  (∀ M : List Fact, OneDesign M →
    (∀ c, mayRead c M = mayReadFirst c M) ∧ ∀ x, x ∈ grantRows M ↔ x ∈ grantRowsFirst M) ∧
  (∀ M : List Fact, (designRows M).length ≤ 1 → grantRows M = grantRowsFirst M) ∧
  (∀ (n : Nat) (P : List Fact), GrantsAsserted S.rules P →
    designRows (iterSpec S.rules n P) = designRows P ∧ grantRows (iterSpec S.rules n P) = grantRows P ∧
      ∀ c, mayRead c (iterSpec S.rules n P) = mayRead c P) ∧
  (∀ (M : List Fact) (req c : String) (W : List String) (k : Nat), Binary M req →
    Den coreTable reg (rateF req c W k).toV (popObj M).toV =
      some (tv (decide (k < (byCallerIn M req c W).length))).toV) ∧
  (∀ (n : Nat) (P : List Fact) (req c : String) (W : List String), (∀ r ∈ S.rules, r.head ≠ req) →
    byCallerIn (iterSpec S.rules n P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (iterSpec S.rules n P) req c W).Nodup)) ∧
  ∀ (n : Nat) (e c : String) (M : List Fact), BinOn S.reprFTs M → ∀ t : Form, t.usesDedup = false →
    ∀ w, evF t (reprSpec S n e c M) = some w →
      Den coreTable reg (Form.comp t (reprF S n e c)).toV (popObj M).toV = some w.toV

/-- Corollary 5 (Subscription representation), over a population M and facts entered whose facts of the designation fact
type and of each fact type the schema constrains are pairs. Facts entered are what the next command takes as its input:
run by the mu, it commits the population the rules derive from M and the facts entered where that validates, and the
representation's form with no further round answers on that population as Proposition 3 says; otherwise it leaves M as
it was. -/
def SubscriptionRepresented (reg : Reg) (S : CSchema) : Prop :=
  ∀ (n : Nat) (M xs : List Fact), BinOn S.reprFTs M → BinOn S.reprFTs xs →
    Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
        createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
        ∀ e c, Den coreTable reg (reprF S 0 e c).toV (popObj (iterSpec S.rules n (M ++ xs))).toV =
          some (reprSpec S 0 e c (iterSpec S.rules n (M ++ xs))).toV) ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F])

/-- Corollary 6 (Closure under admitted extension). An extension Δ of the schema has as its violations the schema's and
its own; admission refuses it exactly where its check fails; and an admitted one is the extended schema, well formed and
so is the extension, whose rules deny no fact type a rule derives and whose description is accepted as it: an accepted
schema again, so every result here holds of it at every later step (app_from_facts at that description). Its command,
run by the mu, commits the population its rules derive, which holds the population and the input, lies below every set
above them that a round leaves as it is and that holds, of each fact type an extended rule denies, only the population's
and the input's facts, and is left as it is by a round; that population has no violation of either schema, and the
extended schema's representation form with no further round answers on it; where neither schema's rules derive the
designation fact type, every link a caller has over the population the schema's own rules derive from the population and
the input, it has over this one; and where no extended rule derives the designation fact type or a fact type the
population and the input designate (GrantsAsserted), the designation, the grants and who may read are those of the
population and the input. -/
def ExtensionClosed (reg : Reg) (S : CSchema) : Prop :=
  ∀ Δ : CSchema,
    (∀ X : List Fact, ucViol (extend S Δ) X = ucViol S X ++ ucViol Δ X ∧
      mcViol (extend S Δ) X = mcViol S X ++ mcViol Δ X) ∧
    ∀ (n : Nat) (P I : List Fact), (admitExt S Δ n P I = none ↔ admitB S Δ n P I = false) ∧
      ∀ S' : CSchema, admitExt S Δ n P I = some S' →
        S' = extend S Δ ∧ WF Δ ∧ WF S' ∧ Join.DeniedFixed S'.rules ∧ readC? (describeC S') = some S' ∧
          Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
            some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
          Finiteness.Sub (P ++ I) (extPop S Δ n P I) ∧
          (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn S'.rules (P ++ I) Q' →
            Finiteness.Sub (stepSpec S'.rules Q') Q' → Finiteness.Sub (extPop S Δ n P I) Q') ∧
          Finiteness.Sub (stepSpec S'.rules (extPop S Δ n P I)) (extPop S Δ n P I) ∧
          validSpec S (extPop S Δ n P I) = true ∧ validSpec Δ (extPop S Δ n P I) = true ∧
          ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = [] ∧
          (∀ e c, Den coreTable reg (reprF S' 0 e c).toV (popObj (extPop S Δ n P I)).toV =
            some (reprSpec S' 0 e c (extPop S Δ n P I)).toV) ∧
          (NoDesign S.rules → NoDesign Δ.rules →
            ∀ e c t, t ∈ linksSpec c (iterSpec S.rules n (P ++ I)) e →
              t ∈ linksSpec c (extPop S Δ n P I) e) ∧
          (GrantsAsserted S'.rules (P ++ I) →
            designRows (extPop S Δ n P I) = designRows (P ++ I) ∧
            grantRows (extPop S Δ n P I) = grantRows (P ++ I) ∧
            ∀ c, mayRead c (extPop S Δ n P I) = mayRead c (P ++ I))

/-! ## Each holds of an app generated from facts -/

theorem schemaIsFacts : SchemaIsFacts := ⟨fun _ _ hQ => readC?_sound hQ, readC?_describeC⟩

theorem readingsCanonical (Sg : Segmenter) : ReadingsCanonical Sg :=
  ⟨fun _ hr => ⟨Verbalization.parse_defined Sg hr, Verbalization.nf_admitted Sg hr⟩,
    fun _ _ h => ⟨Verbalization.nf_idem (Verbalization.roundTrip Sg) h,
      Verbalization.nf_equiv (Verbalization.roundTrip Sg) h⟩,
    fun _ _ h h' e => Verbalization.verbalize_injective Sg h h' e,
    fun sch hs => ⟨Verbalization.roundTripFT Sg sch hs, fun F hF i j hi hj =>
      ⟨Verbalization.parseFT_reading Sg sch hs F hF i hi, Verbalization.readings_equiv Sg sch hs F hF i j hi hj,
        Verbalization.nf_reading Sg sch hs F hF i hi⟩⟩,
    fun F R hlen => Verbalization.render_nouns F R hlen,
    fun a p b q hap haq hw => Verbalization.subsetForm_equiv Sg a p b q hap haq hw,
    fun _ _ _ _ hpq _ _ _ hv => Join.alt_fact (Join.permOf_permB hpq) hv,
    fun ts objs hp => mapM_primary Sg ts objs hp, fun objs => ⟨readC?_schemaOf objs, keepFixed_fixed _ _⟩⟩

theorem derivationFinite_of_facts (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) : DerivationFinite S := by
  intro P
  have hR := (readC?_sound hQ).2.2.2.2
  have hc := close_least S.rules hR P
  exact ⟨fun B h => ⟨fun n => iter_binOn S.rules hR n P h, closeN_binOn S.rules hR (rounds S.rules P) P h⟩,
    fun n => ⟨(iterSpec_least S.rules P n).1, (iterSpec_least S.rules P n).2,
      fun hn x hx =>
        have hs := close_iter S.rules hR P n hn
        (hs x).mp (hc.2.1 x ((stepSpec_same S.rules hs x).mpr hx))⟩,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, fun n hn => close_iter S.rules hR P n hn⟩

theorem stateTransfer_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    StateTransfer reg S := by
  have hS := (readC?_sound hQ).2.2
  exact ⟨fun n P I h => ⟨create_lambda reg S hS n P I h, rfl⟩,
    fun P I h => ⟨createW_mu coreTable_defs S hS P I h, rfl,
      fun n hn => validSpec_same S (close_iter S.rules hS.2.2 (P ++ I) n hn)⟩,
    fun P h => (validate_mu reg S hS P h).1, valid_iff S⟩

theorem transitionControls_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    TransitionControls reg S :=
  fun n P I N du h hst hev hto => controls_mu reg S (readC?_sound hQ).2.2 n P I N h hst hev hto du

theorem representationDerived_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    RepresentationDerived reg S :=
  have hS := (readC?_sound hQ).2.2
  ⟨fun n e c M h => represent_mu reg S hS n e c M h, fun r hr M => (authorize_mu reg S r hr hS M).1⟩

theorem policyRepresentable_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    PolicyRepresentable reg S :=
  have hS := (readC?_sound hQ).2.2
  ⟨fun r hr M => (authorize_mu reg S r hr hS M).2, refused_links, open_links,
    fun M h => ⟨fun c => mayRead_first c M h, grantRows_first M h⟩, grantRows_eq_first,
    fun n _ hg => ⟨(grantRows_iter _ _ hg n).1, (grantRows_iter _ _ hg n).2, fun c => mayRead_iter _ _ hg n c⟩,
    fun M req c W k h => rate_mu reg M req c W k h, fun n P req c W hd => rate_notDerived S.rules n P req c W hd,
    fun n e c M h t ht w hw => transform_mu reg S hS n e c M h t ht w hw⟩

theorem subscriptionRepresented_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    SubscriptionRepresented reg S :=
  fun n M xs hM hxs => subscription reg S (readC?_sound hQ).2.2 n M xs hM hxs

theorem extensionClosed (reg : Reg) (S : CSchema) : ExtensionClosed reg S :=
  fun Δ => ⟨extend_viol S Δ, fun n P I => ⟨admit_refuses S Δ n P I, fun S' ha => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := admit_commits reg S Δ n P I S' ha
    exact ⟨h1, h2, h3, h4, readC?_describeC S' h3, h5⟩⟩⟩

/-! ## The central theorem -/

/-- AN APPLICATION IS GENERATED FROM FACTS. A schema is facts, and readings are facts (SchemaIsFacts,
ReadingsCanonical); and for the schema S read off any accepted schema population, S and the app it compiles to, run by
lambda's own mu over lambda/base's definitions, meet Lemma 1, Theorem 1, Theorem 2's transition controls, Proposition 3
and Corollaries 4, 5 and 6, as stated above. An extension the app admits is an accepted schema again (Corollary 6), so
all of this holds of it too. -/
theorem app_from_facts (reg : Reg) :
    SchemaIsFacts ∧ (∀ Sg, ReadingsCanonical Sg) ∧
      ∀ (Q : List Fact) (S : CSchema), readC? Q = some S →
        DerivationFinite S ∧ StateTransfer reg S ∧ TransitionControls reg S ∧ RepresentationDerived reg S ∧
          PolicyRepresentable reg S ∧ SubscriptionRepresented reg S ∧ ExtensionClosed reg S :=
  ⟨schemaIsFacts, readingsCanonical, fun Q S hQ =>
    ⟨derivationFinite_of_facts Q S hQ, stateTransfer_of_facts reg Q S hQ, transitionControls_of_facts reg Q S hQ,
      representationDerived_of_facts reg Q S hQ, policyRepresentable_of_facts reg Q S hQ,
      subscriptionRepresented_of_facts reg Q S hQ, extensionClosed reg S⟩⟩

end Core
