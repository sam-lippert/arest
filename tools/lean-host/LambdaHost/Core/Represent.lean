import LambdaHost.Core.Grant
import LambdaHost.Core.DedupRuns
/-
AN ENTITY'S REPRESENTATION IS DERIVED FROM THE FACTS THE APP COMMITS (the paper's Proposition 3, and Corollaries 4, 5
and 6, over the core). Each component of what an app shows of an entity e to a caller c is the answer lambda's own mu
gives for one form applied to the population, and the form is built from the schema, the number of rounds, the entity
and the caller alone, never from the population it is applied to:
  - the facts that mention e, in any role (mentionsF);
  - the population after n rounds of the schema's rules (Lemma 1's iterate); over the population an app commits it
    is shown with no further round (Core.SubscriptionRepresented), and from the bound Lemma 1 counts on a round adds
    nothing to it (Core.DerivationFinite);
  - the violations of each uniqueness constraint, an external one's the pairs of its join's rows that agree on every
    value, the players each mandatory constraint misses, and the bindings each membership test's join answers over the
    population beside the literal facts it reads (validation, withLits);
  - the caller's links: the fact type of each fact that mentions e, one entry for each such fact, where the caller may
    read, and none where it may not (linksF). These stand for the nav leg of the engine's links for an entity
    (main:links_for, whose nav links auth:links asks readOp of; its transition leg is Core.Controls'), as a set and not
    entry for entry: here a fact type appears once for each fact of it that mentions e, and the fact types that appear
    are exactly those holding such a fact (linksSpec_mem), where the engine's nav:peers answers each such fact type
    once, with the id it restricts to, and adds the peers of fact types computed on read, which are out of scope. Who
    may read is read off the same population (Core.Grant): an app designates its grant fact type by a fact of the
    population, as the engine reads it, not by its schema; where the population holds no designation the app is open and
    every caller has every link; where it holds one, a caller other than the empty one may read exactly where it holds a
    grant ⟨caller, readOp⟩. The read test is made once for the caller, not once for each fact (allowF). Reading and
    firing are different operations of the one grant fact type, as in the engine: reading is readOp, firing a transition
    is its event (Core.Controls), and both read the grants of the population an app commits, so an app has one notion of
    grant. The engine gates a write before it commits, over the population before the input, so there an input grants
    its own caller nothing unless the app is open; the core's create models no write gate, so here what an input asserts
    counts once it is committed. Only binary designations are modeled; unary and ternary ones are out of scope.
Here grants decide the links component only, as the engine's read of an entity is not asked who
(case:a-read-is-not-asked-who): the other components are what every caller is shown, and a caller who may not read
has no links (refused_links). Refusing such a caller before anything is shown, as the engine's navigation does, is a
refusal of the request, outside these forms.
Closing adds each derived fact the population lacks once, so such a fact is held, and so mentioned and linked, once; n
rounds hold a derived fact once for each way each round derives it.
The representation is their construction (reprF), applied to the population, and represent_mu says that the mu, over
lambda/base's definitions, answers it on every population whose designation fact type and the fact types its mandatory
constraints read hold pairs (reprFTs); facts of other fact types, unary or ternary, may be held beside them. Admission
decides that of the population and the input (binOnB). So no value of the representation arises outside the forms the
app compiles.

The corollaries, over the same forms. Authorization is a join rule, and it decides as it reads: a pair the join answers
is a fact the next round holds. Validation is the commit's check, true exactly where the violation components are empty.
A deontic schema's warnings are the same violation components of its constraints (warnF), and the commit does not read
them, so a deontic constraint warns and commits (Definition 6); they are none exactly where the population holds its
constraints read as alethic.
A rate limit is a count of the caller's requests in a window: a window is given by the instants it holds, and the count
is compared by membership among 0 to k. Where no rule derives the request fact type, the requests counted in the
committed population are those of the population and the input, and where those hold no request twice the count is of
distinct requests; where a rule derives the request fact type, the count includes what it derives, which is not stated
here. A transformation is composition with the representation's form, by a form whose run on the representation applies
dedup only to lists of fewer than 2^63 - 1 members (Fits). Facts entered are what the next create takes as its input:
where the population it closes validates, it commits that population and the representation is the same form over it,
and otherwise the population stays as it was (subscription). A schema extended by another is admitted where the extended
schema is well formed (and so the extension is), its rules and tests list their said legs first and each test's said
legs bind what it reads (JoinsWF), the extended rules are stratified (Core.Strata: stratB), each schema's tests read, of
the literal facts the other states, only those it states itself (LitsApart), the facts of the designation fact type and
of each fact type the extended schema's mandatory constraints read are pairs in the population and the input, the
schema's constraints and the extension's both hold on the population the extended rules close, and each fact type the
extended schema's uniqueness constraints span holds fewer than 2^63 - 1 facts of that population, so that the mu answers
the extended app's create there. Where each schema's tests read, of the literal facts the other states, only those it
states itself, its violations are the schema's and the extension's, the uniqueness violations each as often, an external
uniqueness's after the others, the mandatory violations in order and the tests' bindings as a set; an admitted extension
commits that population, which holds the population and the input, is left as it is by a round, and lies below every set
above them that a round leaves as it is and that holds, of each fact type an extended rule denies, no fact it lacks; it
has no violation and the extended schema's representation form answers on it with no further round. Beyond that size
check, admission asks what the engine's does and no more, so it admits an extension with a rule deriving the designation
fact type, which could close an open app; where neither the schema nor the extension has such a rule and no rule of
either derives a fact type a rule denies, the extended app's designation is the schema app's, its grants only grow,
derived ones included, and every link a caller has over the population the schema's own rules close, it has over the
extended one (extend_keeps_links). Where no rule of either derives the designation fact type or a fact type the
population and the input designate (Core.GrantsAsserted), its designation, grants and readers are those of the
population and the input. A schema names no grant fact type, so an extension cannot name one either, and nothing is
asked of an extension's grant fact type.

Core.App states these as the paper's Proposition 3 and Corollaries 4, 5 and 6, of the app an accepted schema population
compiles to.
-/
namespace Core
open Mu Algebra

/-! ## The components -/

/-- The facts of a population that mention a value, in any role. -/
def mentioning (P : List Fact) (e : String) : List Fact := P.filter fun f => f.2.contains e

/-- Whether a fact's values hold e. -/
def mentionsT (e : String) : Form := .comp (.prim "member") (.pair (.const (.a e)) (.prim "tl"))

/-- The facts that mention e. -/
def mentionsF (e : String) : Form := .filter (mentionsT e)

/-- On the population: the type of each fact that mentions e, one entry for each such fact, where the caller c may
read; none where it may not. Whether c may read is tested once (allowF), and each mentioning fact is paired with that
one answer. -/
def linksF (c e : String) : Form :=
  .comp (.alpha (.comp (.sel 1) (.sel 1)))
    (.comp (.filter (.sel 2)) (.comp (.prim "distr") (.pair (mentionsF e) (allowF c))))

/-- The links of e for the caller c over M: the type of each fact of M that mentions e, one entry for each such fact, so
a fact type is listed as often as its facts mention e, where c may read; none where it may not. -/
def linksSpec (c : String) (M : List Fact) (e : String) : List String :=
  ((mentioning M e).filter fun _ => mayRead c M).map (·.1)

/-- The fact types among a caller's links are exactly those holding a fact that mentions e, where it may read. -/
theorem linksSpec_mem (c : String) (M : List Fact) (e t : String) :
    t ∈ linksSpec c M e ↔ mayRead c M = true ∧ ∃ vs, (t, vs) ∈ M ∧ e ∈ vs := by
  simp only [linksSpec, mentioning, List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨t', vs⟩, ⟨⟨hf, he⟩, hr⟩, rfl⟩
    exact ⟨hr, vs, hf, he⟩
  · rintro ⟨hr, vs, hf, he⟩
    exact ⟨(t, vs), ⟨⟨hf, he⟩, hr⟩, rfl⟩

/-- The violations of every uniqueness constraint, at any arity, then of every external uniqueness constraint. -/
def violUCF (S : CSchema) : Form := catF ((S.ucs.map fun u => ucViolF u.1 u.2) ++ S.xucs.map xucViolF)
/-- The players every mandatory constraint misses. -/
def violMCF (S : CSchema) : Form := catF (S.mcs.map fun m => compileMC m.1 m.2.1 m.2.2)
/-- The bindings every membership test's join answers, over the population beside the literal facts it reads. -/
def violTestF (S : CSchema) : Form := catF (S.tests.map fun q => overLits S q (JoinForm.compileJR q))

def ucViol (S : CSchema) (P : List Fact) : List Obj :=
  (S.ucs.flatMap fun u => (ucSpec P u.1 u.2).map pairObj) ++
    S.xucs.flatMap fun x => (ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj
def mcViol (S : CSchema) (P : List Fact) : List String := S.mcs.flatMap fun m => mcSpec P m.1 m.2.1 m.2.2
def testViol (S : CSchema) (P : List Fact) : List Fact :=
  S.tests.flatMap fun q => Join.derive (withLits S.lits P) q

/-- The representation of e for the caller c, as one form over the population, with n rounds of the rules. -/
def reprF (S : CSchema) (n : Nat) (e c : String) : Form :=
  listF [mentionsF e, .iter n (stepF S.rules), violUCF S, violMCF S, violTestF S, linksF c e]

/-- The representation of e for the caller c, each component defined directly over the population M. -/
def reprSpec (S : CSchema) (n : Nat) (e c : String) (M : List Fact) : Obj :=
  .q [popObj (mentioning M e), popObj (iterSpec S.rules n M), .q (ucViol S M), .q ((mcViol S M).map .a),
    popObj (testViol S M), .q ((linksSpec c M e).map .a)]

/-- A caller who may not read has no links. -/
theorem refused_links (c : String) (M : List Fact) (e : String) (h : mayRead c M = false) : linksSpec c M e = [] := by
  simp [linksSpec, h]

/-- Where the population holds no designation, every caller has the type of every mentioning fact as a link: an app
read from readings is open until its population designates a grant fact type. -/
theorem open_links (c : String) (M : List Fact) (e : String) (h : designRows M = []) :
    linksSpec c M e = (mentioning M e).map (·.1) := by
  simp only [linksSpec, mayRead, h, List.isEmpty_nil, Bool.true_or]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

/-! ## Each form answers its component -/

theorem mentionsT_val (e : String) (f : Fact) : evF (mentionsT e) f.obj = some (tv (f.2.contains e)) := by
  simp only [mentionsT, evF_comp, evF_pair, evF_const, Fact.obj, evF_prim, prim_tl, Option.bind_some]
  exact member_atoms e f.2

theorem mentions_correct (P : List Fact) (e : String) :
    evF (mentionsF e) (popObj P) = some (popObj (mentioning P e)) := by
  rw [mentionsF, popObj, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [mentionsT_val]; rfl), List.filter_map]
  simp [popObj, mentioning, Function.comp_def, mentionsT_val, holds_tv]

theorem links_correct (c e : String) (M : List Fact) (h : Binary M designFT) :
    evF (linksF c e) (popObj M) = some (.q ((linksSpec c M e).map .a)) := by
  have hs : ∀ (y : Obj) (b : Bool), evF (.sel 2) (.q [y, tv b]) = some (tv b) := fun _ _ => rfl
  rw [linksF, evF_comp, evF_comp, evF_comp, evF_pair, mentions_correct, allow_correct c M h]
  simp only [Option.bind_some]
  rw [evF_prim, popObj, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rfl), Option.bind_some, List.filter_map, evF_alpha, List.mapM_map,
    mapM_some (evF ((Form.sel 1).comp (Form.sel 1)) ∘ (fun y => Obj.q [y, tv (mayRead c M)]) ∘ Fact.obj)
      (fun f : Fact => Obj.a f.1) _ (fun _ _ => rfl)]
  simp [linksSpec, Function.comp_def, hs, holds_tv]

theorem violUC_correct (S : CSchema) (P : List Fact) : evF (violUCF S) (popObj P) = some (.q (ucViol S P)) := by
  have hc := cat_obj (popObj P) ((S.ucs.map fun u => (ucViolF u.1 u.2, (ucSpec P u.1 u.2).map pairObj)) ++
      S.xucs.map fun x => (xucViolF x, (ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj))
    (by
      intro fv hfv
      rcases List.mem_append.mp hfv with hu | hx
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
        exact ucViolF_correct P _ _
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
        exact xucViolF_correct P x)
  rw [List.map_append, List.map_map, List.map_map, List.flatMap_append, List.flatMap_map, List.flatMap_map] at hc
  exact hc

theorem violTest_correct (S : CSchema) (P : List Fact) :
    evF (violTestF S) (popObj P) = some (popObj (testViol S P)) := by
  have hc := cat_obj (popObj P) (S.tests.map fun q => (overLits S q (JoinForm.compileJR q),
      (Join.derive (withLits S.lits P) q).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hfv
      rw [overLits_correct, ← derive_litsFor]
      exact JoinForm.compileJR_correct (withLits (litsFor S q) P) q)
  rw [List.map_map, List.flatMap_map] at hc
  rw [show popObj (testViol S P) =
      .q (S.tests.flatMap fun q => (Join.derive (withLits S.lits P) q).map Fact.obj) by
    simp [popObj, testViol, List.map_flatMap]]
  exact hc

theorem violMC_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P) :
    evF (violMCF S) (popObj P) = some (.q ((mcViol S P).map .a)) := by
  have hc := cat_correct (popObj P) (S.mcs.map fun m => (compileMC m.1 m.2.1 m.2.2, mcSpec P m.1 m.2.1 m.2.2))
    (by
      intro fv hfv
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hfv
      have hw := hS.1 m hm
      exact compileMC_correct P m.1 m.2.1 m.2.2 (fun fp hfp => binOn_arity h (mc_role_binFTs hm hfp) _ (hw.1 fp hfp))
        (binOn_arity h (mc_binFTs hm) _ hw.2))
  rw [List.map_map, List.flatMap_map] at hc
  exact hc

theorem listF_correct (x : Obj) : ∀ fs : List (Form × Obj), (∀ fv ∈ fs, evF fv.1 x = some fv.2) →
    evF (listF (fs.map Prod.fst)) x = some (.q (fs.map Prod.snd))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, listF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      listF_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_apndl]
    rfl

/-- The fact types whose facts the representation reads as pairs: the designation's and those the schema's mandatory
constraints are over. -/
def CSchema.reprFTs (S : CSchema) : List String := designFT :: S.binFTs

/-- Proposition 3 over the core: the representation's form answers every component on every population whose
designation fact type and the fact types the schema's mandatory constraints read hold pairs. -/
theorem represent_correct (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact) (h : BinOn S.reprFTs M) :
    evF (reprF S n e c) (popObj M) = some (reprSpec S n e c M) :=
  listF_correct (popObj M)
    [(mentionsF e, popObj (mentioning M e)), (.iter n (stepF S.rules), popObj (iterSpec S.rules n M)),
      (violUCF S, .q (ucViol S M)), (violMCF S, .q ((mcViol S M).map .a)), (violTestF S, popObj (testViol S M)),
      (linksF c e, .q ((linksSpec c M e).map .a))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mentions_correct M e
      · exact iter_correct S.rules n M
      · exact violUC_correct S M
      · exact violMC_correct S hS M (binOn_tail h)
      · exact violTest_correct S M
      · exact links_correct c e M (binOn_binary h List.mem_cons_self))

/-! ## Under the mu -/

theorem listF_noDedup : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (listF fs).usesDedup = false
  | [], _ => rfl
  | f :: fs, h => by
    simp [listF, Form.usesDedup, h f (by simp), listF_noDedup fs (fun g hg => h g (by simp [hg]))]

theorem violUCF_noDedup (S : CSchema) : (violUCF S).usesDedup = false :=
  catF_noDedup ((S.ucs.map fun u : String × List Nat => ucViolF u.1 u.2) ++ S.xucs.map xucViolF)
    (by
      intro f hf
      rcases List.mem_append.mp hf with hu | hx
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu; exact ucViolF_noDedup _ _
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx; exact xucViolF_noDedup x)

theorem violMCF_noDedup (S : CSchema) : (violMCF S).usesDedup = false :=
  catF_noDedup (S.mcs.map fun m : List (String × Nat) × String × Nat => compileMC m.1 m.2.1 m.2.2)
    (by intro f hf; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hf; exact compileMC_noDedup _ _ _)

theorem violTestF_noDedup (S : CSchema) : (violTestF S).usesDedup = false :=
  catF_noDedup (S.tests.map fun q => overLits S q (JoinForm.compileJR q))
    (by
      intro f hf
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf
      exact overLits_noDedup S q (JoinForm.compileJR_noDedup q))

theorem linksF_noDedup (c e : String) : (linksF c e).usesDedup = false := by
  unfold linksF allowF
  split <;> rfl

theorem reprF_noDedup (S : CSchema) (n : Nat) (e c : String) :
    (reprF S n e c).usesDedup = false := by
  apply listF_noDedup
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp [Form.usesDedup, stepF_noDedup S.rules]
  · exact violUCF_noDedup S
  · exact violMCF_noDedup S
  · exact violTestF_noDedup S
  · exact linksF_noDedup c e

/-- **Proposition 3 (Derivability)**, under lambda's own mu over lambda/base's definitions: every component of the
representation of e for the caller c is what the mu answers for one form applied to the population. -/
theorem represent_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact)
    (h : BinOn S.reprFTs M) :
    Den dedupTable reg (reprF S n e c).toV (popObj M).toV = some (reprSpec S n e c M).toV :=
  bridge_pure dedupTable_defs.toCoreDefs _ (reprF_noDedup ..) _ _ (represent_correct S hS n e c M h)

/-- The form is fixed by the schema, the number of rounds, the entity and the caller: one form answers every population
whose designation fact type and the fact types the schema's mandatory constraints read hold pairs, its second component
being the population after that many rounds. -/
theorem derivability_exists (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) :
    ∃ f : Form, ∀ M, BinOn S.reprFTs M → Den dedupTable reg f.toV (popObj M).toV = some (reprSpec S n e c M).toV :=
  ⟨reprF S n e c, fun M h => represent_mu reg S hS n e c M h⟩

/-! ## Corollary 4: authorization, validation, a rate limit and a transformation -/

/-- Authorization is a join rule: the mu answers exactly the pairs it joins, and a pair joined through a rule of the
schema is a fact the next round holds. -/
theorem authorize_mu (reg : Reg) (S : CSchema) (r : Join.JRule) (hr : r ∈ S.rules) (P : List Fact) :
    Den dedupTable reg (JoinForm.compileJR r).toV (popObj P).toV = some (Obj.q ((Join.derive P r).map Fact.obj)).toV ∧
      (Join.Positive r → Join.Safe r → ∀ f, f ∈ Join.derive P r ↔
        ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
          (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
          f = (r.head, r.out.map (Join.ev σ))) ∧
      Finiteness.Sub (Join.derive P r) (stepSpec S.rules P) :=
  ⟨bridge_pure dedupTable_defs.toCoreDefs _ (JoinForm.compileJR_noDedup r) _ _
      (JoinForm.compileJR_correct P r),
    fun hp hs f => Join.mem_derive hp hs f,
    fun _ hf => mem_stepSpec.mpr (Or.inr ⟨r, hr, hf⟩)⟩

/-- A population is valid exactly where the representation's violation components are empty. -/
theorem valid_iff (S : CSchema) (P : List Fact) :
    validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = [] ∧ testViol S P = [] := by
  simp only [validSpec, ucViol, mcViol, testViol, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
  exact ⟨fun ⟨⟨⟨hu, hm⟩, ht⟩, hx⟩ => ⟨⟨hu, hx⟩, hm, ht⟩, fun ⟨⟨hu, hx⟩, hm, ht⟩ => ⟨⟨⟨hu, hm⟩, ht⟩, hx⟩⟩

/-- Validation is the commit's check: the mu answers whether a population is valid where each fact type a uniqueness
constraint spans holds fewer than 2^63 - 1 of its facts (its verdict applies dedup to them), and a population is valid
exactly where the representation's violation components are empty. -/
theorem validate_mu (reg : Reg) (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P)
    (hR : VerdictsFit S P) :
    Den dedupTable reg (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV ∧
      (validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = [] ∧ testViol S P = []) :=
  ⟨bridge dedupTable_defs.toCoreDefs _ (fun _ => dedupSpec dedupTable_defs) _ _ (valid_fits S P hR)
      (valid_correct S hS P h),
    valid_iff S P⟩

/-! ## Definition 6's deontic reading: a deontic constraint warns and commits -/

/-- The warnings of a deontic schema D over a population: the violations of each of its uniqueness constraints and then
of each external one, the players each of its mandatory constraints misses, and the bindings each of its membership
tests answers over the population beside its literal facts. -/
def warnF (D : CSchema) : Form := listF [violUCF D, violMCF D, violTestF D]

/-- The warnings, each component defined directly over the population P. -/
def warnSpec (D : CSchema) (P : List Fact) : Obj :=
  .q [.q (ucViol D P), .q ((mcViol D P).map .a), popObj (testViol D P)]

theorem warn_correct (D : CSchema) (hD : WF D) (P : List Fact) (h : BinOn D.binFTs P) :
    evF (warnF D) (popObj P) = some (warnSpec D P) :=
  listF_correct (popObj P)
    [(violUCF D, .q (ucViol D P)), (violMCF D, .q ((mcViol D P).map .a)), (violTestF D, popObj (testViol D P))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl
      · exact violUC_correct D P
      · exact violMC_correct D hD P h
      · exact violTest_correct D P)

theorem warnF_noDedup (D : CSchema) : (warnF D).usesDedup = false := by
  apply listF_noDedup
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact violUCF_noDedup D
  · exact violMCF_noDedup D
  · exact violTestF_noDedup D

/-- A population is warned of nothing exactly where it is valid under the deontic schema read as alethic. -/
theorem warn_none_iff (D : CSchema) (P : List Fact) :
    warnSpec D P = .q [.q [], .q [], .q []] ↔ validSpec D P = true := by
  rw [valid_iff]
  simp [warnSpec, popObj]

/-- **Definition 6 (Violation), its deontic reading**, under lambda's own mu over lambda/base's definitions: the mu
answers the warnings of a deontic schema over any population whose fact types its mandatory constraints read hold
pairs, applying no dedup, and they are none exactly where the population holds its constraints. A deontic schema is no
part of create's verdict (createWSpec reads the app's schema alone), so its violations warn and the write commits. -/
theorem warn_mu (reg : Reg) (D : CSchema) (hD : WF D) (P : List Fact) (h : BinOn D.binFTs P) :
    Den dedupTable reg (warnF D).toV (popObj P).toV = some (warnSpec D P).toV ∧
      (warnSpec D P = .q [.q [], .q [], .q []] ↔ validSpec D P = true) :=
  ⟨bridge_pure dedupTable_defs.toCoreDefs _ (warnF_noDedup D) _ _ (warn_correct D hD P h), warn_none_iff D P⟩

/-- The caller's requests (binary facts ⟨caller, instant⟩ of the request fact type) at an instant of the window. -/
def byCallerIn (P : List Fact) (req c : String) (W : List String) : List (List String) :=
  (ofType P req).filter fun r => match r with
    | [c', t] => c' == c && W.contains t
    | _ => false

/-- Whether a request is the caller's, at an instant of the window. -/
def rateT (c : String) (W : List String) : Form :=
  and2 (.comp (.prim "eq") (.pair (.sel 1) (.const (.a c))))
    (.comp (.prim "member") (.pair (.sel 2) (.const (.q (W.map .a)))))

/-- Whether the caller made more than k requests in the window: the count is not one of 0 to k. -/
def rateF (req c : String) (W : List String) (k : Nat) : Form :=
  .comp
    (.comp (.prim "not")
      (.comp (.prim "member") (.pair (.prim "length") (.const (.q ((List.range (k + 1)).map .n))))))
    (.comp (.filter (rateT c W)) (rowsF req))

theorem member_nums (m : Nat) (ns : List Nat) :
    prim "member" (.q [.n m, .q (ns.map .n)]) = some (tv (ns.contains m)) := by
  simp only [prim]
  congr 2
  induction ns with
  | nil => rfl
  | cons j ns ih => rw [List.map_cons, List.any_cons, List.contains_cons, ← ih]; rfl

theorem range_contains (k m : Nat) : (!(List.range (k + 1)).contains m) = decide (k < m) := by
  by_cases h : k < m
  · simp [h, List.mem_range]; omega
  · simp [h, List.mem_range]; omega

theorem rateT_val (c c' t : String) (W : List String) :
    evF (rateT c W) (row [c', t]) = some (tv (c' == c && W.contains t)) := by
  simp only [rateT, and2, evF_comp, evF_pair, row, List.map_cons, List.map_nil, evF_sel, evF_const, evF_prim,
    Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, prim_eq, beq_atoms, Nat.add_one_sub_one]
  have h1 : ([Obj.a c', Obj.a t])[1]? = some (Obj.a t) := rfl
  simp only [h1, Option.bind_some]
  rw [evF_prim, member_atoms]
  simp only [Option.bind_some, evF_prim, prim_and]

theorem rate_correct (P : List Fact) (req c : String) (W : List String) (k : Nat) (h : Binary P req) :
    evF (rateF req c W k) (popObj P) = some (tv (decide (k < (byCallerIn P req c W).length))) := by
  have hf : evF (.filter (rateT c W)) (.q ((ofType P req).map row)) = some (.q ((byCallerIn P req c W).map row)) := by
    rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      match r, h r hr with
      | [c', t], _ => rw [rateT_val]; rfl), List.filter_map, byCallerIn]
    congr 3
    apply List.filter_congr
    intro r hr
    match r, h r hr with
    | [c', t], _ => simp [Function.comp, rateT_val, holds_tv]
  rw [rateF, evF_comp, evF_comp, rows_correct, Option.bind_some, hf, Option.bind_some, evF_comp, evF_comp, evF_pair,
    evF_prim, prim_length, evF_const]
  simp only [Option.bind_some, evF_prim, List.length_map]
  rw [member_nums, Option.bind_some, evF_prim, prim_not, range_contains]

/-- Where no rule derives the request fact type, the requests counted in the stratified model are the population's,
and where it holds no request twice they are distinct. -/
theorem rate_notDerived (R : List Join.JRule) (P : List Fact) (req c : String) (W : List String)
    (h : ∀ r ∈ R, r.head ≠ req) :
    byCallerIn (stratSpec R P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (stratSpec R P) req c W).Nodup) := by
  have he : byCallerIn (stratSpec R P) req c W = byCallerIn P req c W := by
    simp only [byCallerIn, ofType_stratSpec R P h]
  exact ⟨he, fun hn => he ▸ hn.filter _⟩

/-- Where no rule or aggregate derives the request fact type, the requests counted in the model are the population's,
distinct where it holds none twice. -/
theorem rate_model (S : CSchema) (P : List Fact) (req c : String) (W : List String) (h : ∀ r ∈ S.lv, r.head ≠ req) :
    byCallerIn (modelSpec S P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (modelSpec S P) req c W).Nodup) := by
  have he : byCallerIn (modelSpec S P) req c W = byCallerIn P req c W := by
    simp only [byCallerIn, ofType_modelSpec S P h]
  exact ⟨he, fun hn => he ▸ hn.filter _⟩

theorem rateF_noDedup (req c : String) (W : List String) (k : Nat) : (rateF req c W k).usesDedup = false := rfl

/-- A rate limit: the mu answers whether the caller made more than k requests at the window's instants. -/
theorem rate_mu (reg : Reg) (P : List Fact) (req c : String) (W : List String) (k : Nat) (h : Binary P req) :
    Den dedupTable reg (rateF req c W k).toV (popObj P).toV =
      some (tv (decide (k < (byCallerIn P req c W).length))).toV :=
  bridge_pure dedupTable_defs.toCoreDefs _ (rateF_noDedup ..) _ _
    (rate_correct P req c W k h)

/-- A transformation of the representation is its composition with the representation's form, by any form whose run
on the representation applies dedup only to lists of fewer than 2^63 - 1 members (Fits), as every form that applies none
does (fits_pure). -/
theorem transform_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact)
    (h : BinOn S.reprFTs M) (t : Form) (ht : Fits t (reprSpec S n e c M)) (w : Obj)
    (hw : evF t (reprSpec S n e c M) = some w) :
    Den dedupTable reg (Form.comp t (reprF S n e c)).toV (popObj M).toV = some w.toV :=
  bridge dedupTable_defs.toCoreDefs _ (fun _ => dedupSpec dedupTable_defs) _ _
    ⟨fits_pure _ (reprF_noDedup ..) _, fun u hu => by
      rw [represent_correct S hS n e c M h] at hu
      cases hu
      exact ht⟩
    (by rw [evF_comp, represent_correct S hS n e c M h, Option.bind_some, hw])

/-! ## Corollary 5: subscription -/

/-- Facts entered are the input of the next create, which closes the entered facts of the population and them stratum
by stratum, and which the mu answers, where every rule and aggregate that derives facts of the designation fact type
derives pairs, where each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of that model and
each aggregate's fold answers on each of its groups. Where it validates, create commits it and the representation is
the same form applied to it with no further round; otherwise the population stays as it was. -/
theorem subscription (reg : Reg) (S : CSchema) (hS : WF S) (hd : RulesOn [designFT] S.rules)
    (hda : AggsOn [designFT] S.aggs) (M xs : List Fact) (hM : BinOn S.reprFTs M) (hxs : BinOn S.reprFTs xs) :
    let C := modelSpec S (entered S.lv (M ++ xs))
    (VerdictsFit S C → answersSpec S (entered S.lv (M ++ xs)) = true →
      Den dedupTable reg (createWV S) (Obj.q [popObj M, popObj xs]).toV = some (createWSpec S M xs).toV) ∧
      (validSpec S C = true →
        createWSpec S M xs = Obj.q [popObj C, T] ∧
        ∀ e c, Den dedupTable reg (reprF S 0 e c).toV (popObj C).toV = some (reprSpec S 0 e c C).toV) ∧
      (validSpec S C = false → createWSpec S M xs = Obj.q [popObj M, F]) := by
  intro C
  have hb : BinOn S.reprFTs (M ++ xs) := binOn_append hM hxs
  refine ⟨createW_lambda reg S hS M xs (binOn_tail hb), fun hv => ⟨?_, fun e c =>
    represent_mu reg S hS 0 e c _ (modelSpec_binOn (rulesOn_append hd hS.2.1) (aggsOn_append hda hS.2.2) _
      (binOn_entered S.lv hb))⟩,
    fun hv => ?_⟩
  · simp only [C] at hv ⊢
    simp only [createWSpec, hv, ↓reduceIte]
  · simp only [C] at hv
    simp only [createWSpec, hv, Bool.false_eq_true, ↓reduceIte]

/-! ## Corollary 6: closure under admitted extension -/

/-- A schema extended by another: their uniqueness and mandatory constraints, rules, membership tests and literal
relations together. -/
def extend (S Δ : CSchema) : CSchema :=
  { ucs := S.ucs ++ Δ.ucs, mcs := S.mcs ++ Δ.mcs, rules := S.rules ++ Δ.rules, tests := S.tests ++ Δ.tests,
    lits := S.lits ++ Δ.lits, xucs := S.xucs ++ Δ.xucs, aggs := S.aggs ++ Δ.aggs }

/-- Each schema's membership tests read, of the literal facts the other states, only those it states itself, so that
joining their literal relations changes what no test of either reads. An extension stating facts of a literal relation
the schema states is admitted where no test of either reads the other's facts of it that it does not state itself, and
its relation is then the two lists' facts together. -/
def LitsApart (S Δ : CSchema) : Prop :=
  (∀ q ∈ S.tests, ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ Δ.lits → (l.ft, v) ∈ S.lits) ∧
    ∀ q ∈ Δ.tests, ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ S.lits → (l.ft, v) ∈ Δ.lits

/-- Of the literal facts the second states, the first's tests read only those the first states. -/
def litsReadB (S Δ : CSchema) : Bool :=
  S.tests.all fun q => q.legs.all fun l => Δ.lits.all fun f => f.1 != l.ft || S.lits.contains f

theorem litsReadB_iff (S Δ : CSchema) : litsReadB S Δ = true ↔
    ∀ q ∈ S.tests, ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ Δ.lits → (l.ft, v) ∈ S.lits := by
  simp only [litsReadB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem]
  constructor
  · intro h q hq l hl v hv
    rcases h q hq l hl _ hv with h | h
    · exact absurd rfl h
    · exact h
  · intro h q hq l hl f hf
    by_cases he : f.1 = l.ft
    · obtain ⟨k, vs⟩ := f
      simp only at he
      subst he
      exact Or.inr (h q hq _ hl vs hf)
    · exact Or.inl he

/-- LitsApart, decided. -/
def litsApartB (S Δ : CSchema) : Bool := litsReadB S Δ && litsReadB Δ S

theorem litsApartB_iff (S Δ : CSchema) : litsApartB S Δ = true ↔ LitsApart S Δ := by
  simp only [litsApartB, Bool.and_eq_true, litsReadB_iff, LitsApart]

/-- A test of a schema reads, over the population beside the extended schema's literal relations, what it reads beside
its own schema's, where the extension's literal facts of each fact type it reads are its schema's. -/
private theorem derive_lits_same (P A B : List Fact) (q : Join.JRule)
    (h : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ B → (l.ft, v) ∈ A) :
    (∀ f, f ∈ Join.derive (withLits (A ++ B) P) q ↔ f ∈ Join.derive (withLits A P) q) ∧
      ∀ f, f ∈ Join.derive (withLits (B ++ A) P) q ↔ f ∈ Join.derive (withLits A P) q :=
  ⟨derive_withLits fun l hl v => by
      rw [List.mem_append]; exact ⟨fun h' => h'.elim id (h l hl v), Or.inl⟩,
    derive_withLits fun l hl v => by
      rw [List.mem_append]; exact ⟨fun h' => h'.elim (h l hl v) id, Or.inr⟩⟩

/-- The extension's violations are the schema's and the extension's, where each schema's tests read, of the literal
facts the other states, only those it states itself: the uniqueness violations each as often, the external ones after
the others, the mandatory violations in order, and the bindings the tests answer as a set. -/
theorem extend_viol (S Δ : CSchema) (hL : LitsApart S Δ) (P : List Fact) :
    (ucViol (extend S Δ) P).Perm (ucViol S P ++ ucViol Δ P) ∧ mcViol (extend S Δ) P = mcViol S P ++ mcViol Δ P ∧
      ∀ f, f ∈ testViol (extend S Δ) P ↔ f ∈ testViol S P ++ testViol Δ P := by
  refine ⟨?_, by simp [mcViol, extend, List.flatMap_append], fun f => ?_⟩
  · simp only [ucViol, extend, List.flatMap_append, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  simp only [testViol, extend, List.flatMap_append, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨q, hq, hf⟩ | ⟨q, hq, hf⟩)
    · exact Or.inl ⟨q, hq, ((derive_lits_same P S.lits Δ.lits q (hL.1 q hq)).1 f).mp hf⟩
    · exact Or.inr ⟨q, hq, ((derive_lits_same P Δ.lits S.lits q (hL.2 q hq)).2 f).mp hf⟩
  · rintro (⟨q, hq, hf⟩ | ⟨q, hq, hf⟩)
    · exact Or.inl ⟨q, hq, ((derive_lits_same P S.lits Δ.lits q (hL.1 q hq)).1 f).mpr hf⟩
    · exact Or.inr ⟨q, hq, ((derive_lits_same P Δ.lits S.lits q (hL.2 q hq)).2 f).mpr hf⟩

theorem extend_valid (S Δ : CSchema) (hL : LitsApart S Δ) (P : List Fact) :
    validSpec (extend S Δ) P = (validSpec S P && validSpec Δ P) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, valid_iff, valid_iff, valid_iff]
  obtain ⟨hu, hm, ht⟩ := extend_viol S Δ hL P
  rw [← List.length_eq_zero_iff, hu.length_eq, List.length_eq_zero_iff, hm, List.append_eq_nil_iff,
    List.append_eq_nil_iff]
  have hT : testViol (extend S Δ) P = [] ↔ testViol S P = [] ∧ testViol Δ P = [] := by
    rw [← List.append_eq_nil_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    exact ⟨fun h f hf => h f ((ht f).mpr hf), fun h f hf => h f ((ht f).mp hf)⟩
  rw [hT]
  constructor
  · rintro ⟨⟨hu1, hu2⟩, ⟨hm1, hm2⟩, ht1, ht2⟩
    exact ⟨⟨hu1, hm1, ht1⟩, hu2, hm2, ht2⟩
  · rintro ⟨⟨hu1, hm1, ht1⟩, hu2, hm2, ht2⟩
    exact ⟨⟨hu1, hu2⟩, ⟨hm1, hm2⟩, ht1, ht2⟩

/-- The population the extended app closes from the entered facts of the population and the input, stratum by
stratum. -/
abbrev extPop (S Δ : CSchema) (P I : List Fact) : List Fact :=
  modelSpec (extend S Δ) (entered (extend S Δ).lv (P ++ I))

/-- What admission checks: the extended schema is well formed (so the extension is), each extended rule and aggregate
that derives the designation fact type derives pairs, its joins list their said legs first and each test's said legs
bind what it reads (JoinsWF), the extended rules and aggregates are stratified, each schema's tests read, of the
literal facts the other states, only those it states itself (LitsApart), the facts of the designation fact type and of
each fact type the extended schema's uniqueness and mandatory constraints are over are pairs in the population and the
input, the schema's constraints and the extension's hold on the population the extended schema closes, each fact type
the extended schema's uniqueness constraints span holds fewer than 2^63 - 1 facts of it, and each extended aggregate's
fold answers on each of its groups, so the mu answers the extended app's create there. -/
def admitB (S Δ : CSchema) (P I : List Fact) : Bool :=
  wfB (extend S Δ) && rulesOnB [designFT] (extend S Δ).rules && aggsOnB [designFT] (extend S Δ).aggs &&
    joinsWFB (extend S Δ) && stratB (extend S Δ).lv && litsApartB S Δ &&
    binOnB (extend S Δ).reprFTs (P ++ I) && validSpec (extend S Δ) (extPop S Δ P I) &&
    verdictsFitB (extend S Δ) (extPop S Δ P I) && answersSpec (extend S Δ) (entered (extend S Δ).lv (P ++ I))

/-- Admission of an extension against the population and the input. -/
def admitExt (S Δ : CSchema) (P I : List Fact) : Option CSchema :=
  if admitB S Δ P I then some (extend S Δ) else none

theorem admit_refuses (S Δ : CSchema) (P I : List Fact) :
    admitExt S Δ P I = none ↔ admitB S Δ P I = false := by
  unfold admitExt; cases admitB S Δ P I <;> simp

/-- A round with more rules over more facts derives more, where of each fact type a rule denies the more facts hold
no more. -/
theorem step_rules_mono (R R' : List Join.JRule) (Q Q' : List Fact) (h : Finiteness.Sub Q Q')
    (hd : Join.DeniedIn R Q Q') : Finiteness.Sub (stepSpec R Q) (stepSpec (R ++ R') Q') := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hdr⟩
  · exact mem_stepSpec.mpr (Or.inl (h _ hx))
  · exact mem_stepSpec.mpr (Or.inr ⟨r, List.mem_append_left _ hr,
      Join.derive_mono_denied h (fun l hl hn v hv => hd r hr l hl hn v hv) x hdr⟩)

/-- More rules derive more, where no rule of either derives a fact type a rule denies. -/
theorem iter_rules_mono (R R' : List Join.JRule) (hok : Join.DeniedFixed (R ++ R')) : ∀ (n : Nat) (P : List Fact),
    Finiteness.Sub (iterSpec R n P) (iterSpec (R ++ R') n P)
  | 0, _ => fun _ hx => hx
  | n + 1, P => by
    show Finiteness.Sub (stepSpec R (iterSpec R n P)) (stepSpec (R ++ R') (iterSpec (R ++ R') n P))
    refine step_rules_mono R R' _ _ (iter_rules_mono R R' hok n P) ?_
    intro r hr l hl hn v hv
    exact sub_iterSpec R P n _ (iterSpec_underived (R ++ R') P
      (fun r' hr' => hok r (List.mem_append_left _ hr) l hl hn r' hr') n v hv)

/-- More rules close to more, where no rule of either derives a fact type a rule denies: what the extended rules close
is a set above the population that a round of the fewer rules leaves as it is and that holds, of each fact type they
deny, only the population's facts, so what the fewer rules close lies below it. -/
theorem close_rules_mono (R R' : List Join.JRule) (hok : Join.DeniedFixed (R ++ R'))
    (P : List Fact) : Finiteness.Sub (closeSpec R P) (closeSpec (R ++ R') P) := by
  have hc := close_least (R ++ R') P
  refine (close_least R P).2.2.1 _ hc.1
    (fun r hr => hc.2.2.2 hok r (List.mem_append_left _ hr)) ?_
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hdr⟩
  · exact hx
  · exact hc.2.1 _ (mem_stepSpec.mpr (Or.inr ⟨r, List.mem_append_left _ hr, hdr⟩))

/-- Where neither the schema nor the extension has an aggregate, no rule of either derives the designation fact type,
nor a fact type a rule of either denies, and no rule of the extension derives the fact type of a fact the schema
enters, every link a caller has over the population the schema closes from the entered facts of the population and the
input, it has over the population the extended schema closes: both are one stratum and close the same entered facts,
the designation is the same over both, the extended rules derive every grant and every mentioning fact the schema's do,
derived grants included, so a caller who may read still may. A rule the extension adds may derive a fact type a rule
denies, and then the extended rules derive fewer of that rule's facts, and a link may go. -/
theorem extend_keeps_links (S Δ : CSchema) (P I : List Fact)
    (hok : Join.DeniedFixed (extend S Δ).rules) (ha : (extend S Δ).aggs = []) (hS : NoDesign S.rules)
    (hΔ : NoDesign Δ.rules) (he : ∀ r ∈ Δ.rules, ∀ f ∈ entered S.rules (P ++ I), r.head ≠ f.1) (c e t : String)
    (ht : t ∈ linksSpec c (modelSpec S (entered S.lv (P ++ I))) e) : t ∈ linksSpec c (extPop S Δ P I) e := by
  have haS : S.aggs = [] := (List.append_eq_nil_iff.mp ha).1
  rw [modelSpec_nil haS, CSchema.lv_nil haS] at ht
  have hx : extPop S Δ P I = stratSpec (extend S Δ).rules (entered (extend S Δ).rules (P ++ I)) := by
    unfold extPop
    rw [modelSpec_nil ha, CSchema.lv_nil ha]
  rw [hx]
  have hokS : Join.DeniedFixed S.rules := fun r hr l hl hn r' hr' =>
    hok r (List.mem_append_left _ hr) l hl hn r' (List.mem_append_left _ hr')
  have hE : NoDesign (extend S Δ).rules := by
    intro ru hru
    rcases List.mem_append.mp hru with h | h
    · exact hS ru h
    · exact hΔ ru h
  have hen : entered (extend S Δ).rules (P ++ I) = entered S.rules (P ++ I) := entered_rules_append S.rules Δ.rules _ he
  have hd : designRows (stratSpec S.rules (entered S.rules (P ++ I))) =
      designRows (stratSpec (extend S Δ).rules (entered (extend S Δ).rules (P ++ I))) :=
    (designRows_entered S.rules hS _).trans (designRows_entered _ hE _).symm
  have hsub : Finiteness.Sub (stratSpec S.rules (entered S.rules (P ++ I)))
      (stratSpec (extend S Δ).rules (entered (extend S Δ).rules (P ++ I))) := by
    rw [hen, stratSpec_fixed hokS, stratSpec_fixed hok]
    exact close_rules_mono S.rules Δ.rules hok _
  simp only [linksSpec, mentioning, List.mem_map, List.mem_filter] at ht ⊢
  obtain ⟨f, ⟨⟨hf, hfe⟩, hr⟩, rfl⟩ := ht
  exact ⟨f, ⟨⟨hsub _ hf, hfe⟩, mayRead_mono hd hsub c hr⟩, rfl⟩

/-- **Corollary 6.** An admitted extension and the extended schema are well formed, the extended schema's joins are as a
reader reads them (JoinsWF), the extended rules and aggregates are stratified, and each schema's tests read, of the
literal facts the other states, only those it states itself (LitsApart). The extended app commits the population it
closes stratum by stratum from the entered facts of the population and the input, as the mu answers, which holds those
facts, is left as it is by a round, and holds every aggregate's facts over it; where neither schema has an aggregate it
lies below every set above them that a round leaves as it is and that holds, of each fact type an extended rule
denies, no fact it lacks: their stratified least model. The schema's constraints and the extension's hold on it with no
violation left, and the extended schema's representation form answers on it with no further round. Where neither the
schema nor the extension has an aggregate, or a rule deriving the designation fact type or a fact type a rule of either
denies, and the extension derives no fact type of a fact the schema enters, every link a caller has over the
population the schema closes from the entered facts, it has over this one; and where no rule or aggregate of either
derives the designation fact type or a fact type the population and the input designate, its designation, grants and
readers are those of the population and the input. -/
theorem admit_commits (reg : Reg) (S Δ : CSchema) (P I : List Fact) (S' : CSchema)
    (ha : admitExt S Δ P I = some S') :
    S' = extend S Δ ∧ WF Δ ∧ WF S' ∧ stratB S'.lv = true ∧ JoinsWF S' ∧ LitsApart S Δ ∧
      Den dedupTable reg (createWV S') (Obj.q [popObj P, popObj I]).toV =
        some (Obj.q [popObj (extPop S Δ P I), T]).toV ∧
      Finiteness.Sub (entered S'.lv (P ++ I)) (extPop S Δ P I) ∧
      (S'.aggs = [] → ∀ Q', Finiteness.Sub (entered S'.rules (P ++ I)) Q' →
        Join.DeniedIn S'.rules (extPop S Δ P I) Q' → Finiteness.Sub (stepSpec S'.rules Q') Q' →
          Finiteness.Sub (extPop S Δ P I) Q') ∧
      Finiteness.Sub (stepSpec S'.rules (extPop S Δ P I)) (extPop S Δ P I) ∧
      (∀ a ∈ S'.aggs, Finiteness.Sub (a.derive (extPop S Δ P I)) (extPop S Δ P I)) ∧
      validSpec S (extPop S Δ P I) = true ∧ validSpec Δ (extPop S Δ P I) = true ∧
      ucViol S' (extPop S Δ P I) = [] ∧ mcViol S' (extPop S Δ P I) = [] ∧ testViol S' (extPop S Δ P I) = [] ∧
      (∀ e c, Den dedupTable reg (reprF S' 0 e c).toV (popObj (extPop S Δ P I)).toV =
        some (reprSpec S' 0 e c (extPop S Δ P I)).toV) ∧
      (Join.DeniedFixed S'.rules → S'.aggs = [] → NoDesign S.rules → NoDesign Δ.rules →
        (∀ r ∈ Δ.rules, ∀ f ∈ entered S.rules (P ++ I), r.head ≠ f.1) →
        ∀ e c t, t ∈ linksSpec c (modelSpec S (entered S.lv (P ++ I))) e →
          t ∈ linksSpec c (extPop S Δ P I) e) ∧
      (GrantsAsserted S'.lv (P ++ I) →
        designRows (extPop S Δ P I) = designRows (P ++ I) ∧ grantRows (extPop S Δ P I) = grantRows (P ++ I) ∧
        ∀ c, mayRead c (extPop S Δ P I) = mayRead c (P ++ I)) := by
  unfold admitExt at ha
  split at ha
  · rename_i hab; injection ha with ha; subst ha
    simp only [admitB, Bool.and_eq_true] at hab
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hdn⟩, hda⟩, hj⟩, hf⟩, hla⟩, hbn⟩, hv⟩, hvf⟩, hans⟩ := hab
    have hL := (litsApartB_iff S Δ).mp hla
    have hok := (stratB_iff _).mp hf
    have hokR : Stratified (extend S Δ).rules :=
      (stratB_iff _).mp (stratB_sub (fun r hr => List.mem_append_left _ hr) hf)
    have h := (binOnB_iff _ _).mp hbn
    have hW := (wfB_iff _).mp hw
    have hWΔ : WF Δ :=
      ⟨fun m hm => hW.1 m (List.mem_append_right _ hm), fun r hr hb => hW.2.1 r (List.mem_append_right _ hr)
        (by simp only [CSchema.binFTs, extend, List.flatMap_append, List.mem_append]; exact Or.inr hb),
        fun a ha => ⟨(hW.2.2 a (List.mem_append_right _ ha)).1, fun hb => (hW.2.2 a (List.mem_append_right _ ha)).2
          (by simp only [CSchema.binFTs, extend, List.flatMap_append, List.mem_append]; exact Or.inr hb)⟩⟩
    have hm := modelSpec_model hok (entered (extend S Δ).lv (P ++ I))
    have hsd := extend_valid S Δ hL (extPop S Δ P I)
    rw [hv] at hsd
    have hb := (Bool.and_eq_true _ _).mp hsd.symm
    have hvi := (valid_iff _ _).mp hv
    refine ⟨rfl, hWΔ, hW, hf, (joinsWFB_iff _).mp hj, hL, ?_, hm.1, fun ha0 => ?_, hm.2.1, hm.2.2, hb.1, hb.2, hvi.1,
      hvi.2.1, hvi.2.2,
      fun e c => represent_mu reg _ hW 0 e c _
        (modelSpec_binOn (rulesOn_append ((rulesOnB_iff _ _).mp hdn) hW.2.1)
          (aggsOn_append ((aggsOnB_iff _ _).mp hda) hW.2.2) _ (binOn_entered _ h)),
      fun hfx ha0 hS hΔ he e c t ht => extend_keeps_links S Δ P I hfx ha0 hS hΔ he c e t ht,
      fun hg => ⟨(grantRows_model _ _ hg).1, (grantRows_model _ _ hg).2, fun c => mayRead_model _ _ hg c⟩⟩
    · rw [createW_lambda reg _ hW P I (binOn_tail h) ((verdictsFitB_iff _ _).mp hvf) hans]
      simp only [createWSpec, extPop] at hv ⊢
      simp only [hv, ↓reduceIte]
    · unfold extPop
      rw [modelSpec_nil ha0, CSchema.lv_nil ha0]
      exact (stratSpec_least hokR _).2.2
  · cases ha

end Core
