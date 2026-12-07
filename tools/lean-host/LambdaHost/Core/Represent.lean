import LambdaHost.Core.Readings
/-
AN ENTITY'S REPRESENTATION IS DERIVED FROM THE FACTS THE APP COMMITS (the paper's Proposition 3, and Corollaries 4, 5
and 6, over the core). Each component of what an app shows of an entity e to a caller c is the answer lambda's own mu
gives for one form applied to the population, and the form is built from the schema, the entity, the caller and the
name of the fact type that grants callers their fact types, never from the population it is applied to:
  - the facts that mention e, in any role (mentionsF);
  - the population after n rounds of the schema's rules (Theorem 1's iteration); over the population an app commits,
    the root shows it with no further round, and where n is at least the bound Lemma 1 counts it is the least model;
  - the violations of each uniqueness constraint, and the players each mandatory constraint misses (validation);
  - the caller's links: the fact types of the facts that mention e which a grant fact ⟨c, fact type⟩ of the
    population permits the caller (linksF), so what a caller may see is itself read off the facts.
The representation is their construction (reprF), and represent_mu says that the mu, over lambda/base's definitions,
answers it on every binary population. So no value of the representation arises outside the forms the app compiles.

The corollaries, over the same forms. Authorization is a join rule, and it decides as it reads: a pair the join
answers is a fact the next round holds. Validation is the commit's check, true exactly where the violation components
are empty. A rate limit is a count of the caller's requests in a window: the core has no order on values, so a window
is given by the instants it holds and the count is compared by membership among 0 to k; where a request fact type
holds no fact twice the count is of distinct requests. A transformation is composition with the representation's form,
by a form that applies no dedup. Facts entered are what the next create takes as its input: where the population it
derives validates, it commits that population and the representation is the same form over it, and otherwise the
population and its representation stay as they were (subscription). A schema extended by another is admitted against
the population the extended rules derive, where the schema's constraints and the extension's both hold there; its
violations are the schema's and the extension's, an admitted extension commits with no violation, and every link the
schema's app shows a caller the extended app shows too, since more rules derive more facts (closure).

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

/-- On ⟨a fact, the grant rows⟩: whether ⟨c, the fact's type⟩ is a grant row. -/
def grantT (c : String) : Form :=
  .comp (.prim "member") (.pair (.pair (.const (.a c)) (.comp (.sel 1) (.sel 1))) (.sel 2))

/-- The fact types, among those the grant fact type g permits the caller c, of the facts that mention e. -/
def linksF (g c e : String) : Form :=
  .comp (.alpha (.comp (.sel 1) (.sel 1)))
    (.comp (.filter (grantT c)) (.comp (.prim "distr") (.pair (mentionsF e) (rowsF g))))

def linksOf (g c : String) (P : List Fact) (e : String) : List String :=
  ((mentioning P e).filter fun f => (ofType P g).contains [c, f.1]).map (·.1)

/-- The violations of every uniqueness constraint, and the players every mandatory constraint misses. -/
def violUCF (S : CSchema) : Form := catF (S.ucs.map fun u => compileUC u.1 u.2)
def violMCF (S : CSchema) : Form := catF (S.mcs.map fun m => compileMC m.1 m.2.1 m.2.2)

def ucViol (S : CSchema) (P : List Fact) : List Obj := S.ucs.flatMap fun u => (ucSpec P u.1 u.2).map pairObj
def mcViol (S : CSchema) (P : List Fact) : List String := S.mcs.flatMap fun m => mcSpec P m.1 m.2.1 m.2.2

/-- The construction [f₁, …, fₙ]. -/
def listF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "apndl") (.pair f (listF fs))

/-- The representation of e for the caller c, as one form, with n rounds of the rules and grants of fact type g. -/
def reprF (S : CSchema) (g : String) (n : Nat) (e c : String) : Form :=
  listF [mentionsF e, .iter n (stepF S.rules), violUCF S, violMCF S, linksF g c e]

/-- The representation of e for the caller c, each component defined directly over the population. -/
def reprSpec (S : CSchema) (g : String) (n : Nat) (e c : String) (P : List Fact) : Obj :=
  .q [popObj (mentioning P e), popObj (iterSpec S.rules n P), .q (ucViol S P), .q ((mcViol S P).map .a),
    .q ((linksOf g c P e).map .a)]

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

theorem grantT_val (c : String) (f : Fact) (G : List (List String)) :
    evF (grantT c) (.q [f.obj, .q (G.map row)]) = some (tv (G.contains [c, f.1])) := by
  have h1 : ([Obj.q (Obj.a f.1 :: f.2.map Obj.a), Obj.q (G.map row)])[1]? = some (Obj.q (G.map row)) := rfl
  simp only [grantT, evF_comp, evF_pair, evF_const, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some,
    Fact.obj, Nat.add_one_sub_one]
  rw [h1, Option.bind_some, Option.bind_some, evF_prim]
  exact member_rows [c, f.1] G

theorem links_correct (g c : String) (P : List Fact) (e : String) :
    evF (linksF g c e) (popObj P) = some (.q ((linksOf g c P e).map .a)) := by
  rw [linksF, evF_comp, evF_comp, evF_comp, evF_pair, mentions_correct, rows_correct]
  simp only [Option.bind_some]
  rw [evF_prim, popObj, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    show (evF (grantT c) (.q [f.obj, .q ((ofType P g).map row)])).isSome = true
    rw [grantT_val]; rfl), Option.bind_some, List.filter_map, evF_alpha, List.mapM_map,
    mapM_some (evF ((Form.sel 1).comp (Form.sel 1)) ∘ (fun y => Obj.q [y, Obj.q ((ofType P g).map row)]) ∘ Fact.obj)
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

/-- Proposition 3 over the core: the representation's form answers every component on every binary population. -/
theorem represent_correct (S : CSchema) (hS : WF S) (g : String) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) : evF (reprF S g n e c) (popObj P) = some (reprSpec S g n e c P) :=
  listF_correct (popObj P)
    [(mentionsF e, popObj (mentioning P e)), (.iter n (stepF S.rules), popObj (iterSpec S.rules n P)),
      (violUCF S, .q (ucViol S P)), (violMCF S, .q ((mcViol S P).map .a)),
      (linksF g c e, .q ((linksOf g c P e).map .a))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl | rfl
      · exact mentions_correct P e
      · exact iter_correct S.rules n P h
      · exact violUC_correct S hS P h
      · exact violMC_correct S hS P h
      · exact links_correct g c P e)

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

theorem reprF_noDedup (S : CSchema) (g : String) (n : Nat) (e c : String) :
    (reprF S g n e c).usesDedup = false := by
  apply listF_noDedup
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact stepF_noDedup S.rules
  · exact catF_noDedup _ (by intro f hf; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact compileUC_noDedup _ _)
  · exact catF_noDedup _ (by intro f hf; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hf; exact compileMC_noDedup _ _ _)
  · rfl

/-- **Proposition 3 (Derivability)**, under lambda's own mu over lambda/base's definitions: every component of the
representation of e for the caller c is what the mu answers for one form applied to the population. -/
theorem represent_mu (reg : Reg) (S : CSchema) (hS : WF S) (g : String) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) :
    Den coreTable reg (reprF S g n e c).toV (popObj P).toV = some (reprSpec S g n e c P).toV :=
  bridge coreTable_defs _ (fun hu => by rw [reprF_noDedup] at hu; cases hu) _ _ (represent_correct S hS g n e c P h)

/-- The form is fixed by the schema, the grant fact type, the number of rounds, the entity and the caller: one form
answers every binary population, its second component being the population after that many rounds. -/
theorem derivability_exists (reg : Reg) (S : CSchema) (hS : WF S) (g : String) (n : Nat) (e c : String) :
    ∃ f : Form, ∀ P, AllBin P → Den coreTable reg f.toV (popObj P).toV = some (reprSpec S g n e c P).toV :=
  ⟨reprF S g n e c, fun P h => represent_mu reg S hS g n e c P h⟩

/-! ## Corollary 4: authorization, validation, a rate limit and a transformation -/

/-- Authorization is a join rule: the mu answers exactly the pairs it joins, and a pair joined through a rule of the
schema is a fact the next round holds. -/
theorem authorize_mu (reg : Reg) (S : CSchema) (p q r : String) (P : List Fact) (h : AllBin P) :
    Den coreTable reg (compileJoin p q r).toV (popObj P).toV = some (Obj.q ((joinSpec P p q).map (derived r))).toV ∧
      ∀ a c, ((a, c) ∈ joinSpec P p q ↔ ∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P) ∧
        ((p, q, r) ∈ S.rules → (∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P) → (r, [a, c]) ∈ stepSpec S.rules P) :=
  ⟨bridge coreTable_defs _ (fun hu => by rw [compileJoin_noDedup] at hu; cases hu) _ _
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
  ⟨bridge coreTable_defs _ (fun hu => by rw [validF_noDedup] at hu; cases hu) _ _ (valid_correct S hS P h),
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

theorem rateF_noDedup (req c : String) (W : List String) (k : Nat) : (rateF req c W k).usesDedup = false := rfl

/-- A rate limit: the mu answers whether the caller made more than k requests at the window's instants; where the
request fact type holds no fact twice, the requests counted are distinct. -/
theorem rate_mu (reg : Reg) (P : List Fact) (h : AllBin P) (req c : String) (W : List String) (k : Nat) :
    Den coreTable reg (rateF req c W k).toV (popObj P).toV =
      some (tv (decide (k < (byCallerIn P req c W).length))).toV ∧
      ((ofType P req).Nodup → (byCallerIn P req c W).Nodup) :=
  ⟨bridge coreTable_defs _ (fun hu => by rw [rateF_noDedup] at hu; cases hu) _ _
      (rate_correct P req c W k (allBin_binary P h req)),
    fun hn => hn.filter _⟩

/-- A transformation of the representation is its composition with the representation's form, by any form that
applies no dedup (one that does is bridged only where theta:dedup is proved to answer the core's dedup). -/
theorem transform_mu (reg : Reg) (S : CSchema) (hS : WF S) (g : String) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) (t : Form) (ht : t.usesDedup = false) (w : Obj) (hw : evF t (reprSpec S g n e c P) = some w) :
    Den coreTable reg (Form.comp t (reprF S g n e c)).toV (popObj P).toV = some w.toV :=
  bridge coreTable_defs _ (fun hu => by simp [Form.usesDedup, ht, reprF_noDedup] at hu) _ _
    (by rw [evF_comp, represent_correct S hS g n e c P h, Option.bind_some, hw])

/-! ## Corollary 5: subscription -/

/-- Facts entered are the input of the next create. Where the population it derives validates, it commits that
population and the representation is the same form applied to it; otherwise the population stays as it was. -/
theorem subscription (reg : Reg) (S : CSchema) (hS : WF S) (g : String) (n : Nat) (M xs : List Fact) (hM : AllBin M)
    (hxs : AllBin xs) :
    Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
        createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
        ∀ e c, Den coreTable reg (reprF S g 0 e c).toV (popObj (iterSpec S.rules n (M ++ xs))).toV =
          some (reprSpec S g 0 e c (iterSpec S.rules n (M ++ xs))).toV) ∧
      (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F]) := by
  have hb : AllBin (M ++ xs) := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hM f hf
    · exact hxs f hf
  refine ⟨create_lambda reg S hS n M xs hb, fun hv => ⟨?_, fun e c =>
    represent_mu reg S hS g 0 e c _ (iter_allBin S.rules n _ hb)⟩, fun hv => ?_⟩
  · simp only [createSpec, hv, ↓reduceIte]
  · simp only [createSpec, hv, Bool.false_eq_true, ↓reduceIte]

/-! ## Corollary 6: closure under admitted extension -/

/-- A schema extended by another: their constraints and rules together. -/
def extend (S Δ : CSchema) : CSchema := ⟨S.ucs ++ Δ.ucs, S.mcs ++ Δ.mcs, S.rules ++ Δ.rules⟩

theorem extend_WF {S Δ : CSchema} (hS : WF S) (hΔ : WF Δ) : WF (extend S Δ) := by
  refine ⟨fun u hu => ?_, fun m hm => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · exact hS.1 u hu
    · exact hΔ.1 u hu
  · rcases List.mem_append.mp hm with hm | hm
    · exact hS.2 m hm
    · exact hΔ.2 m hm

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

/-- Admission of an extension: against the population the extended rules derive, refused where the schema's
constraints or the extension's are violated there. -/
def admitExt (S Δ : CSchema) (n : Nat) (P I : List Fact) : Option CSchema :=
  if validSpec (extend S Δ) (extPop S Δ n P I) then some (extend S Δ) else none

theorem admit_refuses (S Δ : CSchema) (n : Nat) (P I : List Fact) :
    admitExt S Δ n P I = none ↔ validSpec (extend S Δ) (extPop S Δ n P I) = false := by
  unfold admitExt; cases validSpec (extend S Δ) (extPop S Δ n P I) <;> simp

/-- An admitted extension adds no violation: the extended app commits the population its rules derive, where the
schema's constraints and the extension's both hold and no violation is left. -/
theorem admit_commits (reg : Reg) {S Δ : CSchema} (hS : WF S) (hΔ : WF Δ) (n : Nat) (P I : List Fact)
    (h : AllBin (P ++ I)) (S' : CSchema) (ha : admitExt S Δ n P I = some S') :
    S' = extend S Δ ∧
      Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
        some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
      validSpec S (extPop S Δ n P I) = true ∧ validSpec Δ (extPop S Δ n P I) = true ∧
      ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = [] := by
  unfold admitExt at ha
  split at ha
  · rename_i hv; injection ha with ha; subst ha
    have hsd := extend_valid S Δ (extPop S Δ n P I)
    rw [hv] at hsd
    have hb := (Bool.and_eq_true _ _).mp hsd.symm
    have hvi := (valid_iff _ _).mp hv
    refine ⟨rfl, ?_, hb.1, hb.2, hvi.1, hvi.2⟩
    · rw [create_lambda reg _ (extend_WF hS hΔ) n P I h]
      simp only [createSpec, extPop] at hv ⊢
      simp only [hv, ↓reduceIte]
  · cases ha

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

/-- A link shown over a population is shown over any population holding it. -/
theorem linksOf_mono (g c e t : String) {M M' : List Fact} (h : Finiteness.Sub M M') (ht : t ∈ linksOf g c M e) :
    t ∈ linksOf g c M' e := by
  simp only [linksOf, mentioning, List.mem_map, List.mem_filter, List.contains_iff_mem, mem_ofType] at ht ⊢
  obtain ⟨f, ⟨⟨hf, hfe⟩, hg⟩, rfl⟩ := ht
  exact ⟨f, ⟨⟨h _ hf, hfe⟩, h _ hg⟩, rfl⟩

/-- Every link the schema's app shows a caller, the extended app shows too. -/
theorem extend_keeps_links (S Δ : CSchema) (n : Nat) (P I : List Fact) (g c e t : String)
    (ht : t ∈ linksOf g c (iterSpec S.rules n (P ++ I)) e) : t ∈ linksOf g c (extPop S Δ n P I) e :=
  linksOf_mono g c e t (iter_rules_mono S.rules Δ.rules n _) ht

/-- **Corollary 6.** The representation theorem holds over the population an extended schema's rules derive; its
violations are the schema's and the extension's; admission refuses exactly where they are not empty; an admitted
extension commits with none; and every link the schema's app shows, the extended app shows. -/
theorem closure_derivability (reg : Reg) (S Δ : CSchema) (hS : WF S) (hΔ : WF Δ) (g : String) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) :
    (∀ e c, Den coreTable reg (reprF (extend S Δ) g 0 e c).toV (popObj (extPop S Δ n P I)).toV =
      some (reprSpec (extend S Δ) g 0 e c (extPop S Δ n P I)).toV) ∧
      (ucViol (extend S Δ) (extPop S Δ n P I) = ucViol S (extPop S Δ n P I) ++ ucViol Δ (extPop S Δ n P I) ∧
        mcViol (extend S Δ) (extPop S Δ n P I) = mcViol S (extPop S Δ n P I) ++ mcViol Δ (extPop S Δ n P I)) ∧
      (admitExt S Δ n P I = none ↔ validSpec (extend S Δ) (extPop S Δ n P I) = false) ∧
      (∀ S', admitExt S Δ n P I = some S' →
        Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
          some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
        ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = []) ∧
      (∀ e c t, t ∈ linksOf g c (iterSpec S.rules n (P ++ I)) e → t ∈ linksOf g c (extPop S Δ n P I) e) :=
  ⟨fun e c => represent_mu reg _ (extend_WF hS hΔ) g 0 e c _ (iter_allBin _ n _ h), extend_viol S Δ _,
    admit_refuses S Δ n P I,
    fun S' ha => have hc := admit_commits reg hS hΔ n P I h S' ha; ⟨hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩,
    fun e c t ht => extend_keeps_links S Δ n P I g c e t ht⟩

/-! ## The root -/

/-- The root, for what an app shows. Where the app of an accepted schema population commits (its derived population M
validates), M holds the population and the input and is below every set above them a round leaves as it is, and is
the least model where the rounds reach Lemma 1's bound; over M: every entity's representation for every caller is the
mu's answer for a form of the schema, the grant fact type, the entity and the caller, showing M itself with no further
round; the commit's check answers true and no violation is left; each join rule is the mu's answer and decides as it
reads; a rate limit over the caller's requests is the mu's answer, counting distinct requests where none is held twice;
a transformation is the mu's answer for a composition; facts entered are shown through the same form over what the
next create commits; and a schema extended by a well-formed extension is shown the same way, its violations the
schema's and the extension's, admission refusing exactly where they are not empty, an admitted one committing with
none, and every link kept. -/
theorem app_represents (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (g : String) :
    let M := iterSpec S.rules n (P ++ I)
    validSpec S M = true →
      Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Finiteness.Sub (stepSpec S.rules Q') Q' → Finiteness.Sub M Q') ∧
      (rounds S.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec S.rules M) M) ∧
      (∀ e c, Den coreTable reg (reprF S g 0 e c).toV (popObj M).toV = some (reprSpec S g 0 e c M).toV) ∧
      (Den coreTable reg (validF S).toV (popObj M).toV = some (tv true).toV ∧ ucViol S M = [] ∧ mcViol S M = []) ∧
      (∀ p q r, Den coreTable reg (compileJoin p q r).toV (popObj M).toV =
          some (Obj.q ((joinSpec M p q).map (derived r))).toV ∧
        ∀ a c, ((a, c) ∈ joinSpec M p q ↔ ∃ b, (p, [a, b]) ∈ M ∧ (q, [b, c]) ∈ M) ∧
          ((p, q, r) ∈ S.rules → (∃ b, (p, [a, b]) ∈ M ∧ (q, [b, c]) ∈ M) → (r, [a, c]) ∈ stepSpec S.rules M)) ∧
      (∀ req c W k, Den coreTable reg (rateF req c W k).toV (popObj M).toV =
          some (tv (decide (k < (byCallerIn M req c W).length))).toV ∧
        ((ofType M req).Nodup → (byCallerIn M req c W).Nodup)) ∧
      (∀ e c (t : Form), t.usesDedup = false → ∀ w, evF t (reprSpec S g 0 e c M) = some w →
        Den coreTable reg (Form.comp t (reprF S g 0 e c)).toV (popObj M).toV = some w.toV) ∧
      (∀ xs, AllBin xs →
        Den coreTable reg (createF S n).toV (Obj.q [popObj M, popObj xs]).toV = some (createSpec S n M xs).toV ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = true →
          createSpec S n M xs = Obj.q [popObj (iterSpec S.rules n (M ++ xs)), T] ∧
          ∀ e c, Den coreTable reg (reprF S g 0 e c).toV (popObj (iterSpec S.rules n (M ++ xs))).toV =
            some (reprSpec S g 0 e c (iterSpec S.rules n (M ++ xs))).toV) ∧
        (validSpec S (iterSpec S.rules n (M ++ xs)) = false → createSpec S n M xs = Obj.q [popObj M, F])) ∧
      (∀ Δ, WF Δ →
        (∀ e c, Den coreTable reg (reprF (extend S Δ) g 0 e c).toV (popObj (extPop S Δ n P I)).toV =
          some (reprSpec (extend S Δ) g 0 e c (extPop S Δ n P I)).toV) ∧
        (ucViol (extend S Δ) (extPop S Δ n P I) = ucViol S (extPop S Δ n P I) ++ ucViol Δ (extPop S Δ n P I) ∧
          mcViol (extend S Δ) (extPop S Δ n P I) = mcViol S (extPop S Δ n P I) ++ mcViol Δ (extPop S Δ n P I)) ∧
        (admitExt S Δ n P I = none ↔ validSpec (extend S Δ) (extPop S Δ n P I) = false) ∧
        (∀ S', admitExt S Δ n P I = some S' →
          Den coreTable reg (createF S' n).toV (Obj.q [popObj P, popObj I]).toV =
            some (Obj.q [popObj (extPop S Δ n P I), T]).toV ∧
          ucViol S' (extPop S Δ n P I) = [] ∧ mcViol S' (extPop S Δ n P I) = []) ∧
        (∀ e c t, t ∈ linksOf g c M e → t ∈ linksOf g c (extPop S Δ n P I) e)) := by
  intro M hv
  have hS := (readC?_sound hQ).2.2
  have hM : AllBin M := iter_allBin S.rules n _ h
  have hroot := app_from_facts_least reg Q S hQ n P I h
  have hval := validate_mu reg S hS M hM
  refine ⟨?_, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2, fun e c => represent_mu reg S hS g 0 e c M hM,
    ⟨?_, (hval.2.mp hv).1, (hval.2.mp hv).2⟩, fun p q r => authorize_mu reg S p q r M hM,
    fun req c W k => rate_mu reg M hM req c W k,
    fun e c t ht w hw => transform_mu reg S hS g 0 e c M hM t ht w hw,
    fun xs hxs => subscription reg S hS g n M xs hM hxs,
    fun Δ hΔ => closure_derivability reg S Δ hS hΔ g n P I h⟩
  · rw [hroot.1, hroot.2.1]; simp only [M] at hv ⊢; simp only [hv, ↓reduceIte]
  · rw [hval.1, hv]

end Core
