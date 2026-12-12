import LambdaHost.Core.Grant
/-
AN ENTITY'S REPRESENTATION IS DERIVED FROM THE FACTS THE APP COMMITS (the paper's Proposition 3, and Corollaries 4, 5
and 6, over the core). Each component of what an app shows of an entity e to a caller c is the answer lambda's own mu
gives for one form applied to the population, and the form is built from the schema, the entity and the caller alone,
never from the population it is applied to:
  - the facts that mention e, in any role (mentionsF);
  - the population after n rounds of the schema's rules (Theorem 1's iteration); over the population an app commits,
    the root shows it with no further round, and where n is at least the bound Lemma 1 counts it is the least model;
  - the violations of each uniqueness constraint, and the players each mandatory constraint misses (validation);
  - the caller's links: the fact type of each fact that mentions e, one entry for each such fact, where the caller may
    read, and none where it may not (linksF). These stand for the nav leg of the engine's links for an entity
    (main:links_for, whose nav links auth:links asks readOp of; its transition leg is Core.Controls'), as a set and
    not entry for entry: here a fact type appears once for each fact of it that mentions e, and the fact types that
    appear are exactly those holding such a fact (linksSpec_mem), where the engine's nav:peers answers each such fact
    type once, with the id it restricts to, and adds the peers of fact types computed on read, which are out of
    scope. Who may read is read off the same population (Core.Grant): an app
    designates its grant fact type by a fact of the population, as the engine reads it, not by its schema; where the
    population holds no designation the app is open and every caller has every link; where it holds one, a caller
    other than the empty one may read exactly where it holds a grant ⟨caller, readOp⟩. The read test is made once
    for the caller, not once for each fact (allowF). Reading and firing are different operations of the one grant
    fact type, as in the engine: reading is readOp, firing a transition is its event (Core.Controls), and both read
    the grants of the population an app commits, so an app has one notion of grant. The engine gates a write before
    it commits, over the population before the input, so there an input grants its own caller nothing unless the app
    is open; createF models no write gate, so here what an input asserts counts once it is committed. Only binary
    designations are modelled; unary and ternary ones are out of scope.
Here grants decide the links component only, as the engine's read of an entity is not asked who
(case:a-read-is-not-asked-who): the other components are what every caller is shown, and a caller who may not read
has no links (refused_links). Refusing such a caller before anything is shown, as the engine's navigation does, is a
refusal of the request, outside these forms.
The rounds keep every fact a round derives, again where a later round derives it again, so a derived fact is held,
and so mentioned and linked, once for each round that derives it.
The representation is their construction (reprF), applied to the population, and represent_mu says that the mu, over
lambda/base's definitions, answers it on every population whose designation and constrained fact types hold pairs
(reprFTs); facts of other fact types, unary or ternary, may be held beside them. Admission decides that of the
population and the input (binOnB). So no value of the representation arises outside
the forms the app compiles.

The corollaries, over the same forms. Authorization is a join rule, and it decides as it reads: a pair the join
answers is a fact the next round holds. Validation is the commit's check, true exactly where the violation components
are empty. A rate limit is a count of the caller's requests in a window: the core has no order on values, so a window
is given by the instants it holds and the count is compared by membership among 0 to k. Where no rule derives the
request fact type, the requests counted in the committed population are those of the population and the input, and
where those hold no request twice the count is of distinct requests; a derived request fact type is out of scope,
since each round appends what it derives again. A transformation is composition with the representation's form, by a
form that applies no dedup. Facts entered are what the next create takes as its input: where the population it
derives validates, it commits that population and the representation is the same form over it, and otherwise the
population stays as it was (subscription). A schema extended by another is admitted where the extended schema is well
formed (and so the extension is), no extended rule derives a fact type an extended rule denies (Join.DeniedFixed),
the rounds reach Lemma 1's bound for the extended rules, and the schema's constraints and the extension's both hold on the population the extended rules derive. Its violations are the
schema's and the extension's; an admitted extension commits that population, which holds the population and the
input, lies below every set above them a round leaves as it is, and is left as it is by a round, so it is the extended
rules' least model; it has no violation and is shown by the same forms. Admission asks what the engine's does and no
more, so it admits an extension with a rule deriving the designation fact type, which could close an open app; where
neither the schema nor the extension has such a rule, the extended app's designation is the schema app's, its grants
only grow, derived ones included, and it shows every link the schema's app shows (closure). Where no rule of either derives a grant at all (Core.GrantsAsserted), its designation,
grants and readers are those of the population and the input. A schema names no grant fact type, so an extension
cannot name one either: the condition an earlier statement put on an extension's grant fact type is gone with it.

app_represents ties these to the root: over the population an accepted schema population's app commits, each holds.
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

/-- The violations of every uniqueness constraint, and the players every mandatory constraint misses. -/
def violUCF (S : CSchema) : Form := catF (S.ucs.map fun u => compileUC u.1 u.2)
def violMCF (S : CSchema) : Form := catF (S.mcs.map fun m => compileMC m.1 m.2.1 m.2.2)

def ucViol (S : CSchema) (P : List Fact) : List Obj := S.ucs.flatMap fun u => (ucSpec P u.1 u.2).map pairObj
def mcViol (S : CSchema) (P : List Fact) : List String := S.mcs.flatMap fun m => mcSpec P m.1 m.2.1 m.2.2

/-- The construction [f₁, …, fₙ]. -/
def listF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "apndl") (.pair f (listF fs))

/-- The representation of e for the caller c, as one form over the population, with n rounds of the rules. -/
def reprF (S : CSchema) (n : Nat) (e c : String) : Form :=
  listF [mentionsF e, .iter n (stepF S.rules), violUCF S, violMCF S, linksF c e]

/-- The representation of e for the caller c, each component defined directly over the population M. -/
def reprSpec (S : CSchema) (n : Nat) (e c : String) (M : List Fact) : Obj :=
  .q [popObj (mentioning M e), popObj (iterSpec S.rules n M), .q (ucViol S M), .q ((mcViol S M).map .a),
    .q ((linksSpec c M e).map .a)]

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

theorem violUC_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P) :
    evF (violUCF S) (popObj P) = some (.q (ucViol S P)) := by
  have hc := cat_obj (popObj P) (S.ucs.map fun u => (compileUC u.1 u.2, (ucSpec P u.1 u.2).map pairObj))
    (by
      intro fv hfv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hfv
      exact compileUC_correct P _ _ (fun k hk => binOn_arity h (uc_binFTs hu) _ (hS.1 u hu k hk)))
  rw [List.map_map, List.flatMap_map] at hc
  exact hc

theorem violMC_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P) :
    evF (violMCF S) (popObj P) = some (.q ((mcViol S P).map .a)) := by
  have hc := cat_correct (popObj P) (S.mcs.map fun m => (compileMC m.1 m.2.1 m.2.2, mcSpec P m.1 m.2.1 m.2.2))
    (by
      intro fv hfv
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hfv
      have hw := hS.2.1 m hm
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

/-- The fact types whose facts the representation reads as pairs: the designation's and those the schema constrains. -/
def CSchema.reprFTs (S : CSchema) : List String := designFT :: S.binFTs

/-- Proposition 3 over the core: the representation's form answers every component on every population whose
designation and constrained fact types hold pairs. -/
theorem represent_correct (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact) (h : BinOn S.reprFTs M) :
    evF (reprF S n e c) (popObj M) = some (reprSpec S n e c M) :=
  listF_correct (popObj M)
    [(mentionsF e, popObj (mentioning M e)), (.iter n (stepF S.rules), popObj (iterSpec S.rules n M)),
      (violUCF S, .q (ucViol S M)), (violMCF S, .q ((mcViol S M).map .a)),
      (linksF c e, .q ((linksSpec c M e).map .a))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl | rfl
      · exact mentions_correct M e
      · exact iter_correct S.rules hS.2.2 n M
      · exact violUC_correct S hS M (binOn_tail h)
      · exact violMC_correct S hS M (binOn_tail h)
      · exact links_correct c e M (binOn_binary h List.mem_cons_self))

/-! ## Under the mu -/

theorem listF_noDedup : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (listF fs).usesDedup = false
  | [], _ => rfl
  | f :: fs, h => by
    simp [listF, Form.usesDedup, h f (by simp), listF_noDedup fs (fun g hg => h g (by simp [hg]))]

theorem stepF_noDedup (R : List Join.JRule) : (stepF R).usesDedup = false := by
  have : (catF (R.map JoinForm.compileJR)).usesDedup = false :=
    catF_noDedup _ (by intro f hf; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact JoinForm.compileJR_noDedup r)
  simp [stepF, Form.usesDedup, this]

theorem validF_noDedup (S : CSchema) : (validF S).usesDedup = false := by
  apply andAllF_noDedup
  intro f hf
  rcases List.mem_append.mp hf with hu | hm
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
    simp [Form.usesDedup, compileUC_noDedup]
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
    simp [Form.usesDedup, compileMC_noDedup]

theorem violUCF_noDedup (S : CSchema) : (violUCF S).usesDedup = false :=
  catF_noDedup (S.ucs.map fun u : String × List Nat => compileUC u.1 u.2)
    (by intro f hf; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact compileUC_noDedup _ _)

theorem violMCF_noDedup (S : CSchema) : (violMCF S).usesDedup = false :=
  catF_noDedup (S.mcs.map fun m : List (String × Nat) × String × Nat => compileMC m.1 m.2.1 m.2.2)
    (by intro f hf; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hf; exact compileMC_noDedup _ _ _)

theorem linksF_noDedup (c e : String) : (linksF c e).usesDedup = false := by
  unfold linksF allowF
  split <;> rfl

theorem reprF_noDedup (S : CSchema) (n : Nat) (e c : String) :
    (reprF S n e c).usesDedup = false := by
  apply listF_noDedup
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp [Form.usesDedup, stepF_noDedup S.rules]
  · exact violUCF_noDedup S
  · exact violMCF_noDedup S
  · exact linksF_noDedup c e

/-- **Proposition 3 (Derivability)**, under lambda's own mu over lambda/base's definitions: every component of the
representation of e for the caller c is what the mu answers for one form applied to the population. -/
theorem represent_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact)
    (h : BinOn S.reprFTs M) :
    Den coreTable reg (reprF S n e c).toV (popObj M).toV = some (reprSpec S n e c M).toV :=
  bridge_pure coreTable_defs _ (reprF_noDedup ..) _ _ (represent_correct S hS n e c M h)

/-- The form is fixed by the schema, the number of rounds, the entity and the caller: one form answers every
population whose designation and constrained fact types hold pairs, its second component being the population after that many rounds. -/
theorem derivability_exists (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) :
    ∃ f : Form, ∀ M, BinOn S.reprFTs M → Den coreTable reg f.toV (popObj M).toV = some (reprSpec S n e c M).toV :=
  ⟨reprF S n e c, fun M h => represent_mu reg S hS n e c M h⟩

/-! ## Corollary 4: authorization, validation, a rate limit and a transformation -/

/-- Authorization is a join rule: the mu answers exactly the pairs it joins, and a pair joined through a rule of the
schema is a fact the next round holds. -/
theorem authorize_mu (reg : Reg) (S : CSchema) (r : Join.JRule) (hr : r ∈ S.rules) (hS : WF S) (P : List Fact) :
    Den coreTable reg (JoinForm.compileJR r).toV (popObj P).toV = some (Obj.q ((Join.derive P r).map Fact.obj)).toV ∧
      (Join.Positive r → Join.Safe r → ∀ f, f ∈ Join.derive P r ↔
        ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧ f = (r.head, r.out.map (Join.ev σ))) ∧
      Finiteness.Sub (Join.derive P r) (stepSpec S.rules P) :=
  ⟨bridge_pure coreTable_defs _ (JoinForm.compileJR_noDedup r) _ _
      (JoinForm.compileJR_correct P r (hS.2.2 r hr).1),
    fun hp hs f => by
      rw [Join.mem_derive hp hs f, (hS.2.2 r hr).1]
      simp,
    fun f hf => mem_stepSpec.mpr (Or.inr ⟨r, hr, hf⟩)⟩

/-- A population is valid exactly where the representation's violation components are empty. -/
theorem valid_iff (S : CSchema) (P : List Fact) : validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = [] := by
  simp [validSpec, ucViol, mcViol, List.flatMap_eq_nil_iff, List.isEmpty_iff]

/-- Validation is the commit's check: the mu answers whether the population is valid, and it is valid exactly where
the representation's violation components are empty. -/
theorem validate_mu (reg : Reg) (S : CSchema) (hS : WF S) (P : List Fact) (h : BinOn S.binFTs P) :
    Den coreTable reg (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV ∧
      (validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = []) :=
  ⟨bridge_pure coreTable_defs _ (validF_noDedup ..) _ _ (valid_correct S hS P h),
    valid_iff S P⟩

/-- The caller's requests (binary facts ⟨caller, instant⟩ of the request fact type) at an instant of the window. -/
def byCallerIn (P : List Fact) (req c : String) (W : List String) : List (List String) :=
  (ofType P req).filter fun r => match r with
    | [c', t] => c' == c && W.contains t
    | _ => false

/-- Whether a request is the caller's, at an instant of the window. -/
def rateT (c : String) (W : List String) : Form :=
  and2 (.comp (.prim "eq") (.pair (.sel 1) (.const (.a c)))) (.comp (.prim "member") (.pair (.sel 2) (.const (.q (W.map .a)))))

/-- Whether the caller made more than k requests in the window: the count is not one of 0 to k. -/
def rateF (req c : String) (W : List String) (k : Nat) : Form :=
  .comp (.comp (.prim "not") (.comp (.prim "member") (.pair (.prim "length") (.const (.q ((List.range (k + 1)).map .n))))))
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

/-- Where no rule derives the request fact type, the requests counted after any rounds are the population's, and
where it holds no request twice they are distinct. -/
theorem rate_notDerived (R : List Join.JRule) (n : Nat) (P : List Fact) (req c : String) (W : List String)
    (h : ∀ r ∈ R, r.head ≠ req) :
    byCallerIn (iterSpec R n P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (iterSpec R n P) req c W).Nodup) := by
  have he : byCallerIn (iterSpec R n P) req c W = byCallerIn P req c W := by
    simp only [byCallerIn, ofType_iter_notDerived R req h n P]
  exact ⟨he, fun hn => he ▸ hn.filter _⟩

theorem rateF_noDedup (req c : String) (W : List String) (k : Nat) : (rateF req c W k).usesDedup = false := rfl

/-- A rate limit: the mu answers whether the caller made more than k requests at the window's instants. -/
theorem rate_mu (reg : Reg) (P : List Fact) (req c : String) (W : List String) (k : Nat) (h : Binary P req) :
    Den coreTable reg (rateF req c W k).toV (popObj P).toV =
      some (tv (decide (k < (byCallerIn P req c W).length))).toV :=
  bridge_pure coreTable_defs _ (rateF_noDedup ..) _ _
    (rate_correct P req c W k h)

/-- A transformation of the representation is its composition with the representation's form, by any form that
applies no dedup (one that does is bridged only where theta:dedup is proved to answer the core's dedup). -/
theorem transform_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M : List Fact)
    (h : BinOn S.reprFTs M) (t : Form) (ht : t.usesDedup = false) (w : Obj) (hw : evF t (reprSpec S n e c M) = some w) :
    Den coreTable reg (Form.comp t (reprF S n e c)).toV (popObj M).toV = some w.toV :=
  bridge_pure coreTable_defs _ (by simp [Form.usesDedup, ht, reprF_noDedup]) _ _
    (by rw [evF_comp, represent_correct S hS n e c M h, Option.bind_some, hw])

/-! ## Corollary 5: subscription -/

/-- Facts entered are the input of the next create. Where the population it derives validates, it commits that
population and the representation is the same form applied to it; otherwise the population stays as it was. -/
theorem subscription (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (M xs : List Fact) (hM : BinOn S.reprFTs M)
    (hxs : BinOn S.reprFTs xs) :
    Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
        createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
        ∀ e c, Den coreTable reg (reprF S 0 e c).toV (popObj (iterSpec S.rules n (M ++ xs))).toV =
          some (reprSpec S 0 e c (iterSpec S.rules n (M ++ xs))).toV) ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F]) := by
  have hb : BinOn S.reprFTs (M ++ xs) := binOn_append hM hxs
  refine ⟨create_lambda reg S hS n M xs (binOn_tail hb), fun hv => ⟨?_, fun e c =>
    represent_mu reg S hS 0 e c _ (iter_binOn S.rules hS.2.2 n _ hb)⟩, fun hv => ?_⟩
  · simp only [createSpec, hv, ↓reduceIte]
  · simp only [createSpec, hv, Bool.false_eq_true, ↓reduceIte]

/-! ## Corollary 6: closure under admitted extension -/

/-- A schema extended by another: their constraints and rules together. -/
def extend (S Δ : CSchema) : CSchema :=
  { ucs := S.ucs ++ Δ.ucs, mcs := S.mcs ++ Δ.mcs, rules := S.rules ++ Δ.rules }

/-- The extension's violations are the schema's and the extension's. -/
theorem extend_viol (S Δ : CSchema) (P : List Fact) :
    ucViol (extend S Δ) P = ucViol S P ++ ucViol Δ P ∧ mcViol (extend S Δ) P = mcViol S P ++ mcViol Δ P := by
  simp [ucViol, mcViol, extend, List.flatMap_append]

theorem extend_valid (S Δ : CSchema) (P : List Fact) :
    validSpec (extend S Δ) P = (validSpec S P && validSpec Δ P) := by
  simp only [validSpec, extend, List.all_append]
  cases S.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) <;> cases Δ.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) <;>
    cases S.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty) <;>
    cases Δ.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty) <;> rfl

/-- The population the extended app derives from the population and the input. -/
abbrev extPop (S Δ : CSchema) (n : Nat) (P I : List Fact) : List Fact := iterSpec (extend S Δ).rules n (P ++ I)

/-- What admission checks: the extended schema is well formed (so the extension is), the rounds reach Lemma 1's bound
for the extended rules, and the schema's constraints and the extension's hold on the population those rules derive. -/
def admitB (S Δ : CSchema) (n : Nat) (P I : List Fact) : Bool :=
  wfB (extend S Δ) && Join.deniedFixedB (extend S Δ).rules && binOnB (extend S Δ).reprFTs (P ++ I) && decide (rounds (extend S Δ).rules (P ++ I) ≤ n) && validSpec (extend S Δ) (extPop S Δ n P I)

/-- Admission of an extension against the population and the input. -/
def admitExt (S Δ : CSchema) (n : Nat) (P I : List Fact) : Option CSchema :=
  if admitB S Δ n P I then some (extend S Δ) else none

theorem admit_refuses (S Δ : CSchema) (n : Nat) (P I : List Fact) :
    admitExt S Δ n P I = none ↔ admitB S Δ n P I = false := by
  unfold admitExt; cases admitB S Δ n P I <;> simp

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

/-- Where no rule of the schema or the extension derives the designation fact type, nor a fact type a rule of either
denies, every link the schema's app shows a caller, the extended app shows too: the designation is the same over both, the extended rules derive every grant
and every mentioning fact the schema's do, derived grants included, so a caller who may read still may. -/
theorem extend_keeps_links (S Δ : CSchema) (n : Nat) (P I : List Fact) (hok : Join.DeniedFixed (extend S Δ).rules)
    (hS : NoDesign S.rules) (hΔ : NoDesign Δ.rules) (c e t : String)
    (ht : t ∈ linksSpec c (iterSpec S.rules n (P ++ I)) e) : t ∈ linksSpec c (extPop S Δ n P I) e := by
  have hE : NoDesign (extend S Δ).rules := by
    intro ru hru
    rcases List.mem_append.mp hru with h | h
    · exact hS ru h
    · exact hΔ ru h
  have hd : designRows (iterSpec S.rules n (P ++ I)) = designRows (extPop S Δ n P I) :=
    (designRows_iter S.rules hS n _).trans (designRows_iter _ hE n _).symm
  have hsub := iter_rules_mono S.rules Δ.rules hok n (P ++ I)
  simp only [linksSpec, mentioning, List.mem_map, List.mem_filter] at ht ⊢
  obtain ⟨f, ⟨⟨hf, hfe⟩, hr⟩, rfl⟩ := ht
  exact ⟨f, ⟨⟨hsub _ hf, hfe⟩, mayRead_mono hd hsub c hr⟩, rfl⟩

/-- **Corollary 6.** An admitted extension and the extended schema are well formed. The extended app commits the population its rules derive, which holds the population and the
input, lies below every set above them a round leaves as it is, and is left as it is by a round, so it is their least
model. The schema's constraints and the extension's hold on it with no violation left, and it is shown by the same
forms. Where neither the schema nor the extension has a rule deriving the designation fact type, every link the
schema's app shows a caller, the extended app shows; and where no rule of either derives a grant at all, its designation, grants and
readers are those of the population and the input. -/
theorem admit_commits (reg : Reg) (S Δ : CSchema) (n : Nat) (P I : List Fact) (S' : CSchema)
    (ha : admitExt S Δ n P I = some S') :
    S' = extend S Δ ∧ WF Δ ∧ WF S' ∧
      Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
        some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
      Finiteness.Sub (P ++ I) (extPop S Δ n P I) ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn S'.rules (P ++ I) Q' → Finiteness.Sub (stepSpec S'.rules Q') Q' →
        Finiteness.Sub (extPop S Δ n P I) Q') ∧
      Finiteness.Sub (stepSpec S'.rules (extPop S Δ n P I)) (extPop S Δ n P I) ∧
      validSpec S (extPop S Δ n P I) = true ∧ validSpec Δ (extPop S Δ n P I) = true ∧
      ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = [] ∧
      (∀ e c, Den coreTable reg (reprF S' 0 e c).toV (popObj (extPop S Δ n P I)).toV =
        some (reprSpec S' 0 e c (extPop S Δ n P I)).toV) ∧
      (NoDesign S.rules → NoDesign Δ.rules →
        ∀ e c t, t ∈ linksSpec c (iterSpec S.rules n (P ++ I)) e → t ∈ linksSpec c (extPop S Δ n P I) e) ∧
      (GrantsAsserted S'.rules (P ++ I) →
        designRows (extPop S Δ n P I) = designRows (P ++ I) ∧ grantRows (extPop S Δ n P I) = grantRows (P ++ I) ∧
        ∀ c, mayRead c (extPop S Δ n P I) = mayRead c (P ++ I)) := by
  unfold admitExt at ha
  split at ha
  · rename_i hab; injection ha with ha; subst ha
    simp only [admitB, Bool.and_eq_true, decide_eq_true_eq] at hab
    obtain ⟨⟨⟨⟨hw, hf⟩, hbn⟩, hr⟩, hv⟩ := hab
    have hok := (Join.deniedFixedB_iff _).mp hf
    have h := (binOnB_iff _ _).mp hbn
    have hW := (wfB_iff _).mp hw
    have hWΔ : WF Δ :=
      ⟨fun u hu => hW.1 u (List.mem_append_right _ hu), fun m hm => hW.2.1 m (List.mem_append_right _ hm),
        fun r hr => hW.2.2 r (List.mem_append_right _ hr)⟩
    have hl := iterSpec_least (extend S Δ).rules (P ++ I) n
    have hsd := extend_valid S Δ (extPop S Δ n P I)
    rw [hv] at hsd
    have hb := (Bool.and_eq_true _ _).mp hsd.symm
    have hvi := (valid_iff _ _).mp hv
    refine ⟨rfl, hWΔ, hW, ?_, hl.1, hl.2, iterSpec_fixed _ hok hW.2.2 _ n hr, hb.1, hb.2, hvi.1, hvi.2,
      fun e c => represent_mu reg _ hW 0 e c _ (iter_binOn _ hW.2.2 n _ h),
      fun hS hΔ e c t ht => extend_keeps_links S Δ n P I hok hS hΔ c e t ht,
      fun hg => ⟨(grantRows_iter _ _ hg n).1, (grantRows_iter _ _ hg n).2, fun c => mayRead_iter _ _ hg n c⟩⟩
    rw [create_lambda reg _ hW n P I (binOn_tail h)]
    simp only [createSpec, extPop] at hv ⊢
    simp only [hv, ↓reduceIte]
  · cases ha

/-! ## The root -/

/-- The root, for what an app shows. Where the app of an accepted schema population commits (its derived population M
validates), M holds the population and the input and is below every set above them a round leaves as it is, and is
the least model where the rounds reach Lemma 1's bound. Over M: every entity's representation for every caller is the
mu's answer for a form of the schema, the entity and the caller, showing M itself with no further round; a caller who
may not read has no links; where M holds no designation, as for an app read from readings whose
population designates none, every caller has every mentioning fact's type as a link; where every designation fact M
holds designates what the first does, who may read and the grants are those the engine reads, by the first, and where
M holds at most one the grants are the first's as a list; and where no rule derives a
grant, M's designation, grants and readers are those of the population and the input. The commit's check answers
true and no violation is left; each join rule is the mu's answer and decides as it reads; a rate limit over the
caller's requests is the mu's answer, and where no rule derives the request fact type it counts the requests of the
population and the input, distinct where none is held twice; a transformation is the mu's answer for a composition;
facts entered are shown through the same form over what the next create commits; and an extension's violations are
the schema's and the extension's, admission refusing exactly where its check fails, and an admitted one committing
its rules' least model with none, shown the same way, every link kept where neither the schema's rules nor the
extension's derive the designation fact type. -/
theorem app_represents (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : BinOn S.reprFTs (P ++ I)) (hok : Join.DeniedFixed S.rules) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn S.rules (P ++ I) Q' → Finiteness.Sub (stepSpec S.rules Q') Q' →
        Finiteness.Sub M Q') ∧
      (rounds S.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec S.rules M) M) ∧
      (∀ e c, Den coreTable reg (reprF S 0 e c).toV (popObj M).toV = some (reprSpec S 0 e c M).toV) ∧
      (∀ e c, mayRead c M = false → linksSpec c M e = []) ∧
      (designRows M = [] → ∀ e c, linksSpec c M e = (mentioning M e).map (·.1)) ∧
      (OneDesign M → (∀ c, mayRead c M = mayReadFirst c M) ∧ ∀ x, x ∈ grantRows M ↔ x ∈ grantRowsFirst M) ∧
      ((designRows M).length ≤ 1 → grantRows M = grantRowsFirst M) ∧
      (GrantsAsserted S.rules (P ++ I) →
        designRows M = designRows (P ++ I) ∧ grantRows M = grantRows (P ++ I) ∧
        ∀ c, mayRead c M = mayRead c (P ++ I)) ∧
      (Den coreTable reg (validF S).toV (popObj M).toV = some (tv true).toV ∧ ucViol S M = [] ∧ mcViol S M = []) ∧
      (∀ r ∈ S.rules, Den coreTable reg (JoinForm.compileJR r).toV (popObj M).toV =
          some (Obj.q ((Join.derive M r).map Fact.obj)).toV ∧
        (Join.Positive r → Join.Safe r → ∀ f, f ∈ Join.derive M r ↔
          ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ M) ∧ f = (r.head, r.out.map (Join.ev σ))) ∧
        Finiteness.Sub (Join.derive M r) (stepSpec S.rules M)) ∧
      (∀ req c W k, BinOn [req] (P ++ I) → Den coreTable reg (rateF req c W k).toV (popObj M).toV =
          some (tv (decide (k < (byCallerIn M req c W).length))).toV ∧
        ((∀ r ∈ S.rules, r.head ≠ req) →
          byCallerIn M req c W = byCallerIn (P ++ I) req c W ∧
          ((ofType (P ++ I) req).Nodup → (byCallerIn M req c W).Nodup))) ∧
      (∀ e c (t : Form), t.usesDedup = false → ∀ w, evF t (reprSpec S 0 e c M) = some w →
        Den coreTable reg (Form.comp t (reprF S 0 e c)).toV (popObj M).toV = some w.toV) ∧
      (∀ xs, BinOn S.reprFTs xs →
        Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
          createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
          ∀ e c, Den coreTable reg (reprF S 0 e c).toV (popObj (iterSpec S.rules n (M ++ xs))).toV =
            some (reprSpec S 0 e c (iterSpec S.rules n (M ++ xs))).toV) ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F])) ∧
      (∀ Δ,
        (ucViol (extend S Δ) (extPop S Δ n P I) = ucViol S (extPop S Δ n P I) ++ ucViol Δ (extPop S Δ n P I) ∧
          mcViol (extend S Δ) (extPop S Δ n P I) = mcViol S (extPop S Δ n P I) ++ mcViol Δ (extPop S Δ n P I)) ∧
        (admitExt S Δ n P I = none ↔ admitB S Δ n P I = false) ∧
        (∀ S', admitExt S Δ n P I = some S' →
          S' = extend S Δ ∧ WF Δ ∧ WF S' ∧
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
            ∀ e c t, t ∈ linksSpec c M e → t ∈ linksSpec c (extPop S Δ n P I) e) ∧
          (GrantsAsserted S'.rules (P ++ I) →
            designRows (extPop S Δ n P I) = designRows (P ++ I) ∧ grantRows (extPop S Δ n P I) = grantRows (P ++ I) ∧
            ∀ c, mayRead c (extPop S Δ n P I) = mayRead c (P ++ I)))) := by
  intro M hv
  have hS := (readC?_sound hQ).2.2
  have hM : BinOn S.reprFTs M := iter_binOn S.rules hS.2.2 n _ h
  have hroot := app_from_facts_least reg Q S hQ n P I (binOn_tail h) hok
  have hval := validate_mu reg S hS M (binOn_tail hM)
  refine ⟨?_, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2, fun e c => represent_mu reg S hS 0 e c M hM,
    fun e c hc => refused_links c M e hc, fun hd e c => open_links c M e hd,
    fun h1 => ⟨fun c => mayRead_first c M h1, grantRows_first M h1⟩, grantRows_eq_first M,
    fun hg => ⟨(grantRows_iter _ _ hg n).1, (grantRows_iter _ _ hg n).2, fun c => mayRead_iter _ _ hg n c⟩,
    ⟨?_, (hval.2.mp hv).1, (hval.2.mp hv).2⟩, fun r hr => authorize_mu reg S r hr hS M,
    fun req c W k hq => ⟨rate_mu reg M req c W k (binOn_binary (iter_binOn S.rules hS.2.2 n _ hq) List.mem_cons_self), fun hd => rate_notDerived S.rules n (P ++ I) req c W hd⟩,
    fun e c t ht w hw => transform_mu reg S hS 0 e c M hM t ht w hw,
    fun xs hxs => subscription reg S hS n M xs hM hxs,
    fun Δ => ⟨extend_viol S Δ _, admit_refuses S Δ n P I, fun S' ha => admit_commits reg S Δ n P I S' ha⟩⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · rw [hval.1, hv]

end Core
