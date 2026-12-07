import LambdaHost.Core.Readings
/-
AN ENTITY'S REPRESENTATION IS DERIVED FROM THE FACTS THE APP COMMITS (the paper's Proposition 3, and Corollaries 4, 5
and 6, over the core). Each component of what an app shows of an entity e to a caller c is the answer lambda's own mu
gives for one form applied to the population, and the form is built from the schema, the entity and the caller alone,
never from the population it is applied to:
  - the facts that mention e, in any role (mentionsF);
  - the population after n rounds of the schema's rules (Theorem 1's iteration); over the population an app commits,
    the root shows it with no further round, and where n is at least the bound Lemma 1 counts it is the least model;
  - the violations of each uniqueness constraint, and the players each mandatory constraint misses (validation);
  - the caller's links: the fact type of each fact that mentions e, one entry for each such fact, where the caller
    may read (linksF). A grant is a fact ⟨caller, operation⟩ of the schema's grant fact type, the fact type an app
    designates to answer authorization, and as in the engine reading and firing are different operations: following a
    link reads, the operation readOp ("GET", the operation auth:op_of_link gives a navigation link), while firing a
    transition is the operation of its event (Core.Controls). So the caller's links are all of the mentioning facts'
    types where it holds ⟨c, readOp⟩ and none where it does not; grants of a resource as well as an operation are not
    modelled. An accepted schema has no rule deriving the grant fact type (GrantAsserted), so its facts are asserted
    only and the committed population holds exactly the grants of the population and the input; the links read grants
    from the population committed before the input, so no input grants itself links. A schema that names no grant fact
    type is open, as an app that designates no authorization fact type is (auth:default_policy): every caller has
    every link. A schema read from readings names none, since an app designates it by an instance fact of the app,
    which no verbalization of this fragment declares (schemaOf_grant), so its links are every mentioning fact's type
    (readings_links). Here grants decide the links component only: the other components are what a caller the app
    lets read is shown, and refusing a caller who may not read before anything is shown, as the engine does where an
    app designates its grant fact type, is a refusal of the request, outside these forms.
The rounds keep every fact a round derives, again where a later round derives it again, so a derived fact is held,
and so mentioned and linked, once for each round that derives it.
The representation is their construction (reprF), applied to ⟨the population, the population grants are read from⟩,
and represent_mu says that the mu, over lambda/base's definitions, answers it on every binary population. So no value
of the representation arises outside the forms the app compiles.

The corollaries, over the same forms. Authorization is a join rule, and it decides as it reads: a pair the join
answers is a fact the next round holds. Validation is the commit's check, true exactly where the violation components
are empty. A rate limit is a count of the caller's requests in a window: the core has no order on values, so a window
is given by the instants it holds and the count is compared by membership among 0 to k. Where no rule derives the
request fact type, the requests counted in the committed population are those of the population and the input, and
where those hold no request twice the count is of distinct requests; a derived request fact type is out of scope,
since each round appends what it derives again. A transformation is composition with the representation's form, by a
form that applies no dedup. Facts entered are what the next create takes as its input: where the population it
derives validates, it commits that population and the representation is the same form over it, and otherwise the
population stays as it was (subscription). A schema extended by another keeps the schema's grant fact type, so an
extension naming a different one is refused. It is admitted where the extended schema is well formed (and so the
extension is), no rule of either derives the grant fact type, the rounds reach Lemma 1's bound for the extended rules,
and the schema's constraints and the extension's both hold on the population the extended rules derive. Its
violations are the schema's and the extension's; an admitted extension commits that population, which holds the
population and the input, lies below every set above them a round leaves as it is, and is left as it is by a round,
so it is the extended rules' least model, and holds exactly the grant facts of the population and the input; it has no
violation, is shown by the same forms, and shows every link the schema's app shows, since more rules derive more facts
(closure).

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

/-- On ⟨a population, another⟩, a form applied to the first or to the second. -/
theorem on1 (f : Form) (a b : Obj) : evF (.comp f (.sel 1)) (.q [a, b]) = evF f a := rfl
theorem on2 (f : Form) (a b : Obj) : evF (.comp f (.sel 2)) (.q [a, b]) = evF f b := rfl

/-- The operation of reading, as the engine names a navigation link's (auth:op_of_link). -/
def readOp : String := "GET"

/-- On ⟨a fact, the grant rows⟩: whether ⟨c, readOp⟩ is a grant row. -/
def grantT (c : String) : Form :=
  .comp (.prim "member") (.pair (.const (row [c, readOp])) (.sel 2))

/-- On ⟨a population, the population grants are read from⟩: the type of each fact of the first that mentions e, one
entry for each such fact, where a grant fact of g in the second lets the caller c read. -/
def linksF (g c e : String) : Form :=
  .comp (.alpha (.comp (.sel 1) (.sel 1)))
    (.comp (.filter (grantT c)) (.comp (.prim "distr") (.pair (.comp (mentionsF e) (.sel 1)) (.comp (rowsF g) (.sel 2)))))

/-- The links of e for the caller c: the type of each fact of M that mentions e, one entry for each such fact, so a fact
type is listed as often as its facts mention e, where a fact ⟨c, readOp⟩ of the grant fact type g in G lets c read;
none where none does. -/
def linksOf (g c : String) (M G : List Fact) (e : String) : List String :=
  ((mentioning M e).filter fun _ => (ofType G g).contains [c, readOp]).map (·.1)

/-- On ⟨a population, another⟩: the type of each fact of the first that mentions e, one entry for each such fact. -/
def openLinksF (e : String) : Form := .comp (.alpha (.sel 1)) (.comp (mentionsF e) (.sel 1))

/-- The links component: read through the schema's grant fact type, and open where it names none. -/
def linkCompF (S : CSchema) (c e : String) : Form :=
  match S.grant with
  | some g => linksF g c e
  | none => openLinksF e

/-- The links component over M with grants read from G: the links the schema's grant fact type lets the caller read,
and every mentioning fact's type where the schema names no grant fact type. -/
def linksSpec (S : CSchema) (c : String) (M G : List Fact) (e : String) : List String :=
  match S.grant with
  | some g => linksOf g c M G e
  | none => (mentioning M e).map (·.1)

/-- The violations of every uniqueness constraint, and the players every mandatory constraint misses. -/
def violUCF (S : CSchema) : Form := catF (S.ucs.map fun u => compileUC u.1 u.2)
def violMCF (S : CSchema) : Form := catF (S.mcs.map fun m => compileMC m.1 m.2.1 m.2.2)

def ucViol (S : CSchema) (P : List Fact) : List Obj := S.ucs.flatMap fun u => (ucSpec P u.1 u.2).map pairObj
def mcViol (S : CSchema) (P : List Fact) : List String := S.mcs.flatMap fun m => mcSpec P m.1 m.2.1 m.2.2

/-- The construction [f₁, …, fₙ]. -/
def listF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "apndl") (.pair f (listF fs))

/-- The representation of e for the caller c, as one form over ⟨the population, the population grants are read
from⟩, with n rounds of the rules. -/
def reprF (S : CSchema) (n : Nat) (e c : String) : Form :=
  listF [.comp (mentionsF e) (.sel 1), .comp (.iter n (stepF S.rules)) (.sel 1), .comp (violUCF S) (.sel 1),
    .comp (violMCF S) (.sel 1), linkCompF S c e]

/-- The representation of e for the caller c, each component defined directly over the population M and the
population G grants are read from. -/
def reprSpec (S : CSchema) (n : Nat) (e c : String) (M G : List Fact) : Obj :=
  .q [popObj (mentioning M e), popObj (iterSpec S.rules n M), .q (ucViol S M), .q ((mcViol S M).map .a),
    .q ((linksSpec S c M G e).map .a)]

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

theorem member_rows (x : List String) (ys : List (List String)) :
    prim "member" (.q [row x, .q (ys.map row)]) = some (tv (ys.contains x)) := by
  simp only [prim]
  congr 2
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons, List.any_cons, List.contains_cons, ← ih, beq_rows]

theorem grantT_val (c : String) (x : Obj) (G : List (List String)) :
    evF (grantT c) (.q [x, .q (G.map row)]) = some (tv (G.contains [c, readOp])) := by
  have h2 : evF (.sel 2) (.q [x, .q (G.map row)]) = some (.q (G.map row)) := rfl
  rw [grantT, evF_comp, evF_pair, evF_const, Option.bind_some, h2, Option.bind_some, Option.bind_some, evF_prim]
  exact member_rows [c, readOp] G

theorem links_correct (g c : String) (M G : List Fact) (e : String) :
    evF (linksF g c e) (.q [popObj M, popObj G]) = some (.q ((linksOf g c M G e).map .a)) := by
  rw [linksF, evF_comp, evF_comp, evF_comp, evF_pair, on1, on2, mentions_correct, rows_correct]
  simp only [Option.bind_some]
  rw [evF_prim, popObj, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    show (evF (grantT c) (.q [f.obj, .q ((ofType G g).map row)])).isSome = true
    rw [grantT_val]; rfl), Option.bind_some, List.filter_map, evF_alpha, List.mapM_map,
    mapM_some (evF ((Form.sel 1).comp (Form.sel 1)) ∘ (fun y => Obj.q [y, Obj.q ((ofType G g).map row)]) ∘ Fact.obj)
      (fun f : Fact => Obj.a f.1) _ (fun _ _ => rfl)]
  simp [linksOf, Function.comp_def, grantT_val, holds_tv]

theorem violUC_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : AllBin P) :
    evF (violUCF S) (popObj P) = some (.q (ucViol S P)) := by
  have hc := cat_obj (popObj P) (S.ucs.map fun u => (compileUC u.1 u.2, (ucSpec P u.1 u.2).map pairObj))
    (by
      intro fv hfv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hfv
      exact compileUC_correct P _ _ (fun k hk => allBin_arity P h _ _ (hS.1 u hu k hk)))
  rw [List.map_map, List.flatMap_map] at hc
  exact hc

theorem violMC_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : AllBin P) :
    evF (violMCF S) (popObj P) = some (.q ((mcViol S P).map .a)) := by
  have hc := cat_correct (popObj P) (S.mcs.map fun m => (compileMC m.1 m.2.1 m.2.2, mcSpec P m.1 m.2.1 m.2.2))
    (by
      intro fv hfv
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hfv
      have hw := hS.2 m hm
      exact compileMC_correct P m.1 m.2.1 m.2.2 (fun fp hfp => allBin_arity P h _ _ (hw.1 fp hfp))
        (allBin_arity P h _ _ hw.2))
  rw [List.map_map, List.flatMap_map] at hc
  exact hc

theorem listF_correct (x : Obj) : ∀ fs : List (Form × Obj), (∀ fv ∈ fs, evF fv.1 x = some fv.2) →
    evF (listF (fs.map Prod.fst)) x = some (.q (fs.map Prod.snd))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, listF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      listF_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_apndl]
    rfl

theorem openLinks_correct (M G : List Fact) (e : String) :
    evF (openLinksF e) (.q [popObj M, popObj G]) = some (.q (((mentioning M e).map (·.1)).map .a)) := by
  rw [openLinksF, evF_comp, on1, mentions_correct, Option.bind_some, popObj, evF_alpha, List.mapM_map,
    mapM_some (evF (Form.sel 1) ∘ Fact.obj) (fun f : Fact => Obj.a f.1) _ (fun _ _ => rfl)]
  simp [Function.comp_def]

theorem linkComp_correct (S : CSchema) (c : String) (M G : List Fact) (e : String) :
    evF (linkCompF S c e) (.q [popObj M, popObj G]) = some (.q ((linksSpec S c M G e).map .a)) := by
  unfold linkCompF linksSpec
  cases S.grant with
  | some g => exact links_correct g c M G e
  | none => exact openLinks_correct M G e

/-- A schema read from readings is open: a caller's links of e are every mentioning fact's type. -/
theorem readings_links (objs : List Verbalization.Obj) (c : String) (M G : List Fact) (e : String) :
    linksSpec (schemaOf objs) c M G e = (mentioning M e).map (·.1) := by
  unfold linksSpec; rw [schemaOf_grant]

/-- Proposition 3 over the core: the representation's form answers every component on every binary population. -/
theorem represent_correct (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M G : List Fact)
    (h : AllBin M) : evF (reprF S n e c) (.q [popObj M, popObj G]) = some (reprSpec S n e c M G) :=
  listF_correct (.q [popObj M, popObj G])
    [(.comp (mentionsF e) (.sel 1), popObj (mentioning M e)),
      (.comp (.iter n (stepF S.rules)) (.sel 1), popObj (iterSpec S.rules n M)),
      (.comp (violUCF S) (.sel 1), .q (ucViol S M)), (.comp (violMCF S) (.sel 1), .q ((mcViol S M).map .a)),
      (linkCompF S c e, .q ((linksSpec S c M G e).map .a))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl | rfl
      · exact (on1 _ _ _).trans (mentions_correct M e)
      · exact (on1 _ _ _).trans (iter_correct S.rules n M h)
      · exact (on1 _ _ _).trans (violUC_correct S hS M h)
      · exact (on1 _ _ _).trans (violMC_correct S hS M h)
      · exact linkComp_correct S c M G e)

/-! ## Under the mu -/

theorem listF_noDedup : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (listF fs).usesDedup = false
  | [], _ => rfl
  | f :: fs, h => by
    simp [listF, Form.usesDedup, h f (by simp), listF_noDedup fs (fun g hg => h g (by simp [hg]))]

theorem stepF_noDedup (R : List Rule) : (stepF R).usesDedup = false := by
  have : (catF (R.map fun ru => compileJoin ru.1 ru.2.1 ru.2.2)).usesDedup = false :=
    catF_noDedup _ (by intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl)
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

theorem reprF_noDedup (S : CSchema) (n : Nat) (e c : String) :
    (reprF S n e c).usesDedup = false := by
  apply listF_noDedup
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp [Form.usesDedup, stepF_noDedup S.rules]
  · simp [Form.usesDedup, violUCF_noDedup S]
  · simp [Form.usesDedup, violMCF_noDedup S]
  · unfold linkCompF; cases S.grant <;> rfl

/-- **Proposition 3 (Derivability)**, under lambda's own mu over lambda/base's definitions: every component of the
representation of e for the caller c is what the mu answers for one form applied to the population. -/
theorem represent_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M G : List Fact)
    (h : AllBin M) :
    Den coreTable reg (reprF S n e c).toV (Obj.q [popObj M, popObj G]).toV = some (reprSpec S n e c M G).toV :=
  bridge_pure coreTable_defs _ (reprF_noDedup ..) _ _ (represent_correct S hS n e c M G h)

/-- The form is fixed by the schema, the number of rounds, the entity and the caller: one form answers every binary
population, its second component being the population after that many rounds. -/
theorem derivability_exists (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) :
    ∃ f : Form, ∀ M G, AllBin M →
      Den coreTable reg f.toV (Obj.q [popObj M, popObj G]).toV = some (reprSpec S n e c M G).toV :=
  ⟨reprF S n e c, fun M G h => represent_mu reg S hS n e c M G h⟩

/-! ## Corollary 4: authorization, validation, a rate limit and a transformation -/

/-- Authorization is a join rule: the mu answers exactly the pairs it joins, and a pair joined through a rule of the
schema is a fact the next round holds. -/
theorem authorize_mu (reg : Reg) (S : CSchema) (p q r : String) (P : List Fact) (h : AllBin P) :
    Den coreTable reg (compileJoin p q r).toV (popObj P).toV = some (Obj.q ((joinSpec P p q).map (derived r))).toV ∧
      ∀ a c, ((a, c) ∈ joinSpec P p q ↔ ∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P) ∧
        ((p, q, r) ∈ S.rules → (∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P) → (r, [a, c]) ∈ stepSpec S.rules P) :=
  ⟨bridge_pure coreTable_defs _ (compileJoin_noDedup ..) _ _
      (join_correct P p q r (allBin_binary P h p) (allBin_binary P h q)),
    fun a c => ⟨mem_joinSpec, fun hr hb => mem_stepSpec.mpr (Or.inr ⟨(p, q, r), hr, a, c, rfl, mem_joinSpec.mpr hb⟩)⟩⟩

/-- A population is valid exactly where the representation's violation components are empty. -/
theorem valid_iff (S : CSchema) (P : List Fact) : validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = [] := by
  simp [validSpec, ucViol, mcViol, List.flatMap_eq_nil_iff, List.isEmpty_iff]

/-- Validation is the commit's check: the mu answers whether the population is valid, and it is valid exactly where
the representation's violation components are empty. -/
theorem validate_mu (reg : Reg) (S : CSchema) (hS : WF S) (P : List Fact) (h : AllBin P) :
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
theorem rate_notDerived (R : List Rule) (n : Nat) (P : List Fact) (req c : String) (W : List String)
    (h : ∀ ru ∈ R, ru.2.2 ≠ req) :
    byCallerIn (iterSpec R n P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (iterSpec R n P) req c W).Nodup) := by
  have he : byCallerIn (iterSpec R n P) req c W = byCallerIn P req c W := by
    simp only [byCallerIn, ofType_iter_notDerived R req h n P]
  exact ⟨he, fun hn => he ▸ hn.filter _⟩

theorem rateF_noDedup (req c : String) (W : List String) (k : Nat) : (rateF req c W k).usesDedup = false := rfl

/-- A rate limit: the mu answers whether the caller made more than k requests at the window's instants. -/
theorem rate_mu (reg : Reg) (P : List Fact) (h : AllBin P) (req c : String) (W : List String) (k : Nat) :
    Den coreTable reg (rateF req c W k).toV (popObj P).toV =
      some (tv (decide (k < (byCallerIn P req c W).length))).toV :=
  bridge_pure coreTable_defs _ (rateF_noDedup ..) _ _
    (rate_correct P req c W k (allBin_binary P h req))

/-- A transformation of the representation is its composition with the representation's form, by any form that
applies no dedup (one that does is bridged only where theta:dedup is proved to answer the core's dedup). -/
theorem transform_mu (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (e c : String) (M G : List Fact)
    (h : AllBin M) (t : Form) (ht : t.usesDedup = false) (w : Obj) (hw : evF t (reprSpec S n e c M G) = some w) :
    Den coreTable reg (Form.comp t (reprF S n e c)).toV (Obj.q [popObj M, popObj G]).toV = some w.toV :=
  bridge_pure coreTable_defs _ (by simp [Form.usesDedup, ht, reprF_noDedup]) _ _
    (by rw [evF_comp, represent_correct S hS n e c M G h, Option.bind_some, hw])

/-! ## Corollary 5: subscription -/

/-- Facts entered are the input of the next create. Where the population it derives validates, it commits that
population and the representation is the same form applied to it, its grants read from M; otherwise the population
stays as it was. -/
theorem subscription (reg : Reg) (S : CSchema) (hS : WF S) (n : Nat) (M xs : List Fact) (hM : AllBin M)
    (hxs : AllBin xs) :
    Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
        createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
        ∀ e c, Den coreTable reg (reprF S 0 e c).toV (Obj.q [popObj (iterSpec S.rules n (M ++ xs)), popObj M]).toV =
          some (reprSpec S 0 e c (iterSpec S.rules n (M ++ xs)) M).toV) ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F]) := by
  have hb : AllBin (M ++ xs) := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hM f hf
    · exact hxs f hf
  refine ⟨create_lambda reg S hS n M xs hb, fun hv => ⟨?_, fun e c =>
    represent_mu reg S hS 0 e c _ M (iter_allBin S.rules n _ hb)⟩, fun hv => ?_⟩
  · simp only [createSpec, hv, ↓reduceIte]
  · simp only [createSpec, hv, Bool.false_eq_true, ↓reduceIte]

/-! ## Corollary 6: closure under admitted extension -/

/-- A schema extended by another: their constraints and rules together, under the schema's grant fact type (admission
refuses an extension that names a different one). -/
def extend (S Δ : CSchema) : CSchema := ⟨S.ucs ++ Δ.ucs, S.mcs ++ Δ.mcs, S.rules ++ Δ.rules, S.grant⟩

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

/-- What admission checks: the extension names no grant fact type or the schema's, the extended schema is well formed
(so the extension is) and no rule of either derives the schema's grant fact type, the rounds reach Lemma 1's bound for
the extended rules, and the schema's constraints and the extension's hold on the population those rules derive. -/
def admitB (S Δ : CSchema) (n : Nat) (P I : List Fact) : Bool :=
  (Δ.grant.isNone || decide (Δ.grant = S.grant)) && wfB (extend S Δ) && grantAssertedB (extend S Δ) &&
    decide (rounds (extend S Δ).rules (P ++ I) ≤ n) &&
    validSpec (extend S Δ) (extPop S Δ n P I)

/-- Admission of an extension against the population and the input. -/
def admitExt (S Δ : CSchema) (n : Nat) (P I : List Fact) : Option CSchema :=
  if admitB S Δ n P I then some (extend S Δ) else none

theorem admit_refuses (S Δ : CSchema) (n : Nat) (P I : List Fact) :
    admitExt S Δ n P I = none ↔ admitB S Δ n P I = false := by
  unfold admitExt; cases admitB S Δ n P I <;> simp

/-- A round with more rules over more facts derives more. -/
theorem step_rules_mono (R R' : List Rule) (Q Q' : List Fact) (h : Finiteness.Sub Q Q') :
    Finiteness.Sub (stepSpec R Q) (stepSpec (R ++ R') Q') := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨ru, hru, a, c, rfl, hac⟩
  · exact mem_stepSpec.mpr (Or.inl (h _ hx))
  · obtain ⟨b, h1, h2⟩ := mem_joinSpec.mp hac
    exact mem_stepSpec.mpr (Or.inr ⟨ru, List.mem_append_left _ hru, a, c, rfl, mem_joinSpec.mpr ⟨b, h _ h1, h _ h2⟩⟩)

theorem iter_rules_mono (R R' : List Rule) : ∀ (n : Nat) (P : List Fact),
    Finiteness.Sub (iterSpec R n P) (iterSpec (R ++ R') n P)
  | 0, _ => fun _ hx => hx
  | n + 1, P => step_rules_mono R R' _ _ (iter_rules_mono R R' n P)

/-- A link shown over a population is shown over any population holding it, the grants read from the same one. -/
theorem linksOf_mono (g c e t : String) {M M' : List Fact} (G : List Fact) (h : Finiteness.Sub M M')
    (ht : t ∈ linksOf g c M G e) : t ∈ linksOf g c M' G e := by
  simp only [linksOf, mentioning, List.mem_map, List.mem_filter] at ht ⊢
  obtain ⟨f, ⟨⟨hf, hfe⟩, hg⟩, rfl⟩ := ht
  exact ⟨f, ⟨⟨h _ hf, hfe⟩, hg⟩, rfl⟩

/-- Every link the schema's app shows a caller, the extended app shows too. -/
theorem extend_keeps_links (S Δ : CSchema) (n : Nat) (P I G : List Fact) (c e t : String)
    (ht : t ∈ linksSpec S c (iterSpec S.rules n (P ++ I)) G e) : t ∈ linksSpec (extend S Δ) c (extPop S Δ n P I) G e := by
  unfold linksSpec at ht ⊢
  simp only [extend] at ⊢
  cases hg : S.grant with
  | none =>
    rw [hg] at ht
    simp only [List.mem_map, mentioning, List.mem_filter] at ht ⊢
    obtain ⟨f, ⟨hf, hfe⟩, rfl⟩ := ht
    exact ⟨f, ⟨iter_rules_mono S.rules Δ.rules n _ _ hf, hfe⟩, rfl⟩
  | some g =>
    rw [hg] at ht
    exact linksOf_mono g c e t G (iter_rules_mono S.rules Δ.rules n _) ht

/-- **Corollary 6.** An admitted extension names no grant fact type or the schema's and is well formed, and so is the
extended schema, with no rule deriving the grant fact type. The extended app commits the population its rules derive,
which holds the population and the input, lies below every set above them a round leaves as it is, and is left as it
is by a round, so it is their least model, and which holds exactly the grant facts of the population and the input.
The schema's constraints and the extension's hold on it with no violation left; it is shown by the same forms, grants
read from the population before the input; and every link the schema's app shows a caller, the extended app shows. -/
theorem admit_commits (reg : Reg) (S Δ : CSchema) (n : Nat) (P I : List Fact) (h : AllBin (P ++ I)) (S' : CSchema)
    (ha : admitExt S Δ n P I = some S') :
    S' = extend S Δ ∧ (Δ.grant = none ∨ Δ.grant = S.grant) ∧ WF Δ ∧ WF S' ∧ GrantAsserted S' ∧
      (∀ g, S'.grant = some g → ofType (extPop S Δ n P I) g = ofType (P ++ I) g) ∧
      Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
        some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
      Finiteness.Sub (P ++ I) (extPop S Δ n P I) ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Finiteness.Sub (stepSpec S'.rules Q') Q' →
        Finiteness.Sub (extPop S Δ n P I) Q') ∧
      Finiteness.Sub (stepSpec S'.rules (extPop S Δ n P I)) (extPop S Δ n P I) ∧
      validSpec S (extPop S Δ n P I) = true ∧ validSpec Δ (extPop S Δ n P I) = true ∧
      ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = [] ∧
      (∀ e c, Den coreTable reg (reprF S' 0 e c).toV (Obj.q [popObj (extPop S Δ n P I), popObj P]).toV =
        some (reprSpec S' 0 e c (extPop S Δ n P I) P).toV) ∧
      (∀ e c t, t ∈ linksSpec S c (iterSpec S.rules n (P ++ I)) P e → t ∈ linksSpec S' c (extPop S Δ n P I) P e) := by
  unfold admitExt at ha
  split at ha
  · rename_i hab; injection ha with ha; subst ha
    simp only [admitB, Bool.and_eq_true, decide_eq_true_eq] at hab
    obtain ⟨⟨⟨⟨hn, hw⟩, hga⟩, hr⟩, hv⟩ := hab
    have hW := (wfB_iff _).mp hw
    have hG := (grantAssertedB_iff _).mp hga
    have hn' : Δ.grant = none ∨ Δ.grant = S.grant := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] using hn
    have hWΔ : WF Δ := ⟨fun u hu => hW.1 u (List.mem_append_right _ hu), fun m hm => hW.2 m (List.mem_append_right _ hm)⟩
    have hl := iterSpec_least (extend S Δ).rules (P ++ I) n
    have hsd := extend_valid S Δ (extPop S Δ n P I)
    rw [hv] at hsd
    have hb := (Bool.and_eq_true _ _).mp hsd.symm
    have hvi := (valid_iff _ _).mp hv
    refine ⟨rfl, hn', hWΔ, hW, hG, fun g hg => ofType_iter_grant hG hg n _, ?_, hl.1, hl.2, iterSpec_fixed _ _ n hr, hb.1, hb.2,
      hvi.1, hvi.2,
      fun e c => represent_mu reg _ hW 0 e c _ P (iter_allBin _ n _ h),
      fun e c t ht => extend_keeps_links S Δ n P I P c e t ht⟩
    rw [create_lambda reg _ hW n P I h]
    simp only [createSpec, extPop] at hv ⊢
    simp only [hv, ↓reduceIte]
  · cases ha

/-! ## The root -/

/-- The root, for what an app shows. Where the app of an accepted schema population commits (its derived population M
validates), M holds the population and the input and is below every set above them a round leaves as it is, and is
the least model where the rounds reach Lemma 1's bound; M holds exactly the grant facts of the population and the
input, no rule deriving them; over M: every entity's representation for every caller is the
mu's answer for a form of the schema, the entity and the caller, showing M itself with no further round and reading
grants from the population before the input; the commit's check answers true and no violation is left; each join
rule is the mu's answer and decides as it reads; a rate limit over the caller's requests is the mu's answer, and where
no rule derives the request fact type it counts the requests of the population and the input, distinct where none is
held twice; a transformation is the mu's answer for a composition; facts entered are shown through the same form over
what the next create commits; and an extension's violations are the schema's and the extension's, admission refusing
exactly where its check fails, and an admitted one, naming no grant fact type or the schema's, committing its rules' least
model with none, which holds exactly the grant facts of the population and the input, shown the same way, every link
kept. -/
theorem app_represents (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Finiteness.Sub (stepSpec S.rules Q') Q' → Finiteness.Sub M Q') ∧
      (rounds S.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec S.rules M) M) ∧
      (∀ g, S.grant = some g → ofType M g = ofType (P ++ I) g) ∧
      (∀ e c, Den coreTable reg (reprF S 0 e c).toV (Obj.q [popObj M, popObj P]).toV =
        some (reprSpec S 0 e c M P).toV) ∧
      (Den coreTable reg (validF S).toV (popObj M).toV = some (tv true).toV ∧ ucViol S M = [] ∧ mcViol S M = []) ∧
      (∀ p q r, Den coreTable reg (compileJoin p q r).toV (popObj M).toV =
          some (Obj.q ((joinSpec M p q).map (derived r))).toV ∧
        ∀ a c, ((a, c) ∈ joinSpec M p q ↔ ∃ b, (p, [a, b]) ∈ M ∧ (q, [b, c]) ∈ M) ∧
          ((p, q, r) ∈ S.rules → (∃ b, (p, [a, b]) ∈ M ∧ (q, [b, c]) ∈ M) → (r, [a, c]) ∈ stepSpec S.rules M)) ∧
      (∀ req c W k, Den coreTable reg (rateF req c W k).toV (popObj M).toV =
          some (tv (decide (k < (byCallerIn M req c W).length))).toV ∧
        ((∀ ru ∈ S.rules, ru.2.2 ≠ req) →
          byCallerIn M req c W = byCallerIn (P ++ I) req c W ∧
          ((ofType (P ++ I) req).Nodup → (byCallerIn M req c W).Nodup))) ∧
      (∀ e c (t : Form), t.usesDedup = false → ∀ w, evF t (reprSpec S 0 e c M P) = some w →
        Den coreTable reg (Form.comp t (reprF S 0 e c)).toV (Obj.q [popObj M, popObj P]).toV = some w.toV) ∧
      (∀ xs, AllBin xs →
        Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
          createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
          ∀ e c, Den coreTable reg (reprF S 0 e c).toV (Obj.q [popObj (iterSpec S.rules n (M ++ xs)), popObj M]).toV =
            some (reprSpec S 0 e c (iterSpec S.rules n (M ++ xs)) M).toV) ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F])) ∧
      (∀ Δ,
        (ucViol (extend S Δ) (extPop S Δ n P I) = ucViol S (extPop S Δ n P I) ++ ucViol Δ (extPop S Δ n P I) ∧
          mcViol (extend S Δ) (extPop S Δ n P I) = mcViol S (extPop S Δ n P I) ++ mcViol Δ (extPop S Δ n P I)) ∧
        (admitExt S Δ n P I = none ↔ admitB S Δ n P I = false) ∧
        (∀ S', admitExt S Δ n P I = some S' →
          S' = extend S Δ ∧ (Δ.grant = none ∨ Δ.grant = S.grant) ∧ WF Δ ∧ WF S' ∧ GrantAsserted S' ∧
          (∀ g, S'.grant = some g → ofType (extPop S Δ n P I) g = ofType (P ++ I) g) ∧
          Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
            some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
          Finiteness.Sub (P ++ I) (extPop S Δ n P I) ∧
          (∀ Q', Finiteness.Sub (P ++ I) Q' → Finiteness.Sub (stepSpec S'.rules Q') Q' →
            Finiteness.Sub (extPop S Δ n P I) Q') ∧
          Finiteness.Sub (stepSpec S'.rules (extPop S Δ n P I)) (extPop S Δ n P I) ∧
          validSpec S (extPop S Δ n P I) = true ∧ validSpec Δ (extPop S Δ n P I) = true ∧
          ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = [] ∧
          (∀ e c, Den coreTable reg (reprF S' 0 e c).toV (Obj.q [popObj (extPop S Δ n P I), popObj P]).toV =
            some (reprSpec S' 0 e c (extPop S Δ n P I) P).toV) ∧
          (∀ e c t, t ∈ linksSpec S c M P e → t ∈ linksSpec S' c (extPop S Δ n P I) P e))) := by
  intro M hv
  have hS := (readC?_sound hQ).2.2.1
  have hG := (readC?_sound hQ).2.2.2
  have hM : AllBin M := iter_allBin S.rules n _ h
  have hroot := app_from_facts_least reg Q S hQ n P I h
  have hval := validate_mu reg S hS M hM
  refine ⟨?_, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2, fun g hg => ofType_iter_grant hG hg n _,
    fun e c => represent_mu reg S hS 0 e c M P hM,
    ⟨?_, (hval.2.mp hv).1, (hval.2.mp hv).2⟩, fun p q r => authorize_mu reg S p q r M hM,
    fun req c W k => ⟨rate_mu reg M hM req c W k, fun hd => rate_notDerived S.rules n (P ++ I) req c W hd⟩,
    fun e c t ht w hw => transform_mu reg S hS 0 e c M P hM t ht w hw,
    fun xs hxs => subscription reg S hS n M xs hM hxs,
    fun Δ => ⟨extend_viol S Δ _, admit_refuses S Δ n P I, fun S' ha => admit_commits reg S Δ n P I h S' ha⟩⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · rw [hval.1, hv]

end Core
