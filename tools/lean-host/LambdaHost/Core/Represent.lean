import LambdaHost.Core.Readings
/-
AN ENTITY'S REPRESENTATION IS DERIVED FROM THE FACTS THE APP COMMITS (the paper's Proposition 3, and Corollaries 4, 5
and 6, over the core). Each component of what an app shows of an entity e to a caller c is the answer lambda's own mu
gives for one form applied to the population, and the form is built from the schema, the entity and the caller alone,
never from the population it is applied to:
  - the facts that mention e, in any role (mentionsF);
  - the population with every fact the schema's rules derive, round by round (Theorem 1's iteration);
  - the violations of each uniqueness constraint, and the players each mandatory constraint misses (validation);
  - the caller's links: the fact types, among those the caller is permitted, of the facts that mention e (linksF).
The representation is their construction (reprF), and represent_mu says that the mu, over lambda/base's definitions,
answers it on every binary population. So no value of the representation arises outside the forms the app compiles.

The corollaries, over the same forms. Authorization is a join rule, and it decides as it reads: a pair the join
answers is a fact the next round holds. Validation is the commit's check, true exactly where the violation components
are empty. A rate limit is a count of the caller's requests in a window: the core has no order on values, so a window
is given by the instants it holds and the count is compared by membership among 0 to k; a window given by its two
bounds needs an order the core's primitives do not have. A transformation is composition with the representation's
form. Entering a fact changes the representation only through the same form applied to the population with the fact
(subscription). A schema extended by an admitted extension is a schema the representation theorem holds for, its
violations are the schema's and the extension's, and admission refuses exactly an extension whose constraints the
population breaks, so an admitted extension adds no violation (closure).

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

/-- Whether a fact's type is one of a list. -/
def linkT (perm : List String) : Form := .comp (.prim "member") (.pair (.sel 1) (.const (.q (perm.map .a))))

/-- The fact types, among those permitted, of the facts that mention e. -/
def linksF (perm : List String) (e : String) : Form := .comp (.alpha (.sel 1)) (.comp (.filter (linkT perm)) (mentionsF e))

def linksOf (perm : List String) (P : List Fact) (e : String) : List String :=
  ((mentioning P e).filter fun f => perm.contains f.1).map (·.1)

/-- The violations of every uniqueness constraint, and the players every mandatory constraint misses. -/
def violUCF (S : CSchema) : Form := catF (S.ucs.map fun u => compileUC u.1 u.2)
def violMCF (S : CSchema) : Form := catF (S.mcs.map fun m => compileMC m.1 m.2.1 m.2.2)

def ucViol (S : CSchema) (P : List Fact) : List Obj := S.ucs.flatMap fun u => (ucSpec P u.1 u.2).map pairObj
def mcViol (S : CSchema) (P : List Fact) : List String := S.mcs.flatMap fun m => mcSpec P m.1 m.2.1 m.2.2

/-- The fact types each caller is permitted. -/
abbrev Access := String → List String

/-- The construction [f₁, …, fₙ]. -/
def listF : List Form → Form
  | [] => .const (.q [])
  | f :: fs => .comp (.prim "apndl") (.pair f (listF fs))

/-- The representation of e for the caller c, as one form. -/
def reprF (S : CSchema) (perm : Access) (n : Nat) (e c : String) : Form :=
  listF [mentionsF e, .iter n (stepF S.rules), violUCF S, violMCF S, linksF (perm c) e]

/-- The representation of e for the caller c, each component defined directly over the population. -/
def reprSpec (S : CSchema) (perm : Access) (n : Nat) (e c : String) (P : List Fact) : Obj :=
  .q [popObj (mentioning P e), popObj (iterSpec S.rules n P), .q (ucViol S P), .q ((mcViol S P).map .a),
    .q ((linksOf (perm c) P e).map .a)]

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

theorem linkT_val (perm : List String) (f : Fact) : evF (linkT perm) f.obj = some (tv (perm.contains f.1)) := by
  simp only [linkT, evF_comp, evF_pair, evF_const, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_prim]
  exact member_atoms f.1 perm

theorem links_correct (perm : List String) (P : List Fact) (e : String) :
    evF (linksF perm e) (popObj P) = some (.q ((linksOf perm P e).map .a)) := by
  rw [linksF, evF_comp, evF_comp, mentions_correct, Option.bind_some, popObj, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [linkT_val]; rfl), Option.bind_some, List.filter_map, evF_alpha, List.mapM_map,
    mapM_some (evF (.sel 1) ∘ Fact.obj) (fun f : Fact => Obj.a f.1) _ (fun _ _ => rfl)]
  simp [linksOf, Function.comp_def, linkT_val, holds_tv]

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
theorem represent_correct (S : CSchema) (hS : WF S) (perm : Access) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) : evF (reprF S perm n e c) (popObj P) = some (reprSpec S perm n e c P) :=
  listF_correct (popObj P)
    [(mentionsF e, popObj (mentioning P e)), (.iter n (stepF S.rules), popObj (iterSpec S.rules n P)),
      (violUCF S, .q (ucViol S P)), (violMCF S, .q ((mcViol S P).map .a)),
      (linksF (perm c) e, .q ((linksOf (perm c) P e).map .a))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl | rfl
      · exact mentions_correct P e
      · exact iter_correct S.rules n P h
      · exact violUC_correct S hS P h
      · exact violMC_correct S hS P h
      · exact links_correct (perm c) P e)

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

theorem reprF_noDedup (S : CSchema) (perm : Access) (n : Nat) (e c : String) :
    (reprF S perm n e c).usesDedup = false := by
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
theorem represent_mu (reg : Reg) (S : CSchema) (hS : WF S) (perm : Access) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) :
    Den coreTable reg (reprF S perm n e c).toV (popObj P).toV = some (reprSpec S perm n e c P).toV :=
  bridge coreTable_defs _ (fun hu => by rw [reprF_noDedup] at hu; cases hu) _ _ (represent_correct S hS perm n e c P h)

/-- The form is fixed by the schema, the entity and the caller: one form answers every population. -/
theorem derivability_exists (reg : Reg) (S : CSchema) (hS : WF S) (perm : Access) (n : Nat) (e c : String) :
    ∃ f : Form, ∀ P, AllBin P → Den coreTable reg f.toV (popObj P).toV = some (reprSpec S perm n e c P).toV :=
  ⟨reprF S perm n e c, fun P h => represent_mu reg S hS perm n e c P h⟩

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

/-- Validation is the commit's check: the mu answers whether the population is valid, and it is valid exactly where
the representation's violation components are empty. -/
theorem validate_mu (reg : Reg) (S : CSchema) (hS : WF S) (P : List Fact) (h : AllBin P) :
    Den coreTable reg (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV ∧
      (validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = []) := by
  refine ⟨bridge coreTable_defs _ (fun hu => by rw [validF_noDedup] at hu; cases hu) _ _ (valid_correct S hS P h), ?_⟩
  simp [validSpec, ucViol, mcViol, List.flatMap_eq_nil_iff, List.isEmpty_iff]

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

/-- A rate limit: the mu answers whether the caller made more than k requests at the window's instants. -/
theorem rate_mu (reg : Reg) (P : List Fact) (h : AllBin P) (req c : String) (W : List String) (k : Nat) :
    Den coreTable reg (rateF req c W k).toV (popObj P).toV =
      some (tv (decide (k < (byCallerIn P req c W).length))).toV :=
  bridge coreTable_defs _ (fun hu => by rw [rateF_noDedup] at hu; cases hu) _ _
    (rate_correct P req c W k (allBin_binary P h req))

/-- A transformation of the representation is its composition with the representation's form. -/
theorem transform_mu (reg : Reg) (S : CSchema) (hS : WF S) (perm : Access) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) (g : Form) (hg : g.usesDedup = false) (w : Obj) (hw : evF g (reprSpec S perm n e c P) = some w) :
    Den coreTable reg (Form.comp g (reprF S perm n e c)).toV (popObj P).toV = some w.toV :=
  bridge coreTable_defs _ (fun hu => by simp [Form.usesDedup, hg, reprF_noDedup] at hu) _ _
    (by rw [evF_comp, represent_correct S hS perm n e c P h, Option.bind_some, hw])

/-! ## Corollary 5: subscription -/

/-- A binary fact entered changes the representation only through the same form, applied to the population with it. -/
theorem subscription (reg : Reg) (S : CSchema) (hS : WF S) (perm : Access) (n : Nat) (e c : String) (P : List Fact)
    (h : AllBin P) (x : Fact) (hx : x.2.length = 2) :
    Den coreTable reg (reprF S perm n e c).toV (popObj (P ++ [x])).toV = some (reprSpec S perm n e c (P ++ [x])).toV :=
  represent_mu reg S hS perm n e c _ (by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h f hf
    · rw [List.mem_singleton.mp hf]; exact hx)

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

/-- Admission of an extension against the population: refused where its constraints are violated. -/
def admitExt (S Δ : CSchema) (P : List Fact) : Option CSchema := if validSpec Δ P then some (extend S Δ) else none

theorem admit_refuses (S Δ : CSchema) (P : List Fact) : admitExt S Δ P = none ↔ validSpec Δ P = false := by
  unfold admitExt; cases validSpec Δ P <;> simp

/-- An admitted extension adds no violation: the population is as valid under it as under the schema. -/
theorem admit_adds_no_violation (S Δ S' : CSchema) (P : List Fact) (h : admitExt S Δ P = some S') :
    S' = extend S Δ ∧ validSpec S' P = validSpec S P := by
  unfold admitExt at h
  split at h
  · rename_i hv; injection h with h; subst h
    refine ⟨rfl, ?_⟩
    rw [extend_valid, hv, Bool.and_true]
  · cases h

/-- **Corollary 6.** The representation theorem holds for a schema extended by an admitted extension, whose
violations are the schema's and the extension's, and which adds none. -/
theorem closure_derivability (reg : Reg) (S Δ : CSchema) (hS : WF S) (hΔ : WF Δ) (perm : Access) (n : Nat)
    (P : List Fact) (h : AllBin P) :
    (∀ e c, Den coreTable reg (reprF (extend S Δ) perm n e c).toV (popObj P).toV =
      some (reprSpec (extend S Δ) perm n e c P).toV) ∧
      (ucViol (extend S Δ) P = ucViol S P ++ ucViol Δ P ∧ mcViol (extend S Δ) P = mcViol S P ++ mcViol Δ P) ∧
      (admitExt S Δ P = none ↔ validSpec Δ P = false) ∧
      (∀ S', admitExt S Δ P = some S' → validSpec S' P = validSpec S P) :=
  ⟨fun e c => represent_mu reg _ (extend_WF hS hΔ) perm n e c P h, extend_viol S Δ P, admit_refuses S Δ P,
    fun S' h' => (admit_adds_no_violation S Δ S' P h').2⟩

/-! ## The root -/

/-- The root, for what an app shows. Over the population the app of an accepted schema population commits (the
root's M), every entity's representation for every caller is the mu's answer for a form of the schema, the entity
and the caller; the commit's check is the mu's answer and holds exactly where the violation components are empty; a
join rule decides as it reads; a rate limit over the caller's requests is the mu's answer; a transformation is the
mu's answer for a composition; a binary fact entered is shown through the same forms; and a schema extended by a well
formed extension is shown the same way, its violations the schema's and the extension's, an admitted one adding none. -/
theorem app_represents (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : AllBin (P ++ I)) (perm : Access) :
    let M := iterSpec S.rules n (P ++ I)
    Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec S n P I).toV ∧
      (∀ e c, Den coreTable reg (reprF S perm n e c).toV (popObj M).toV = some (reprSpec S perm n e c M).toV) ∧
      (Den coreTable reg (validF S).toV (popObj M).toV = some (tv (validSpec S M)).toV ∧
        (validSpec S M = true ↔ ucViol S M = [] ∧ mcViol S M = [])) ∧
      (∀ p q r a c, (p, q, r) ∈ S.rules → (∃ b, (p, [a, b]) ∈ M ∧ (q, [b, c]) ∈ M) →
        (r, [a, c]) ∈ stepSpec S.rules M) ∧
      (∀ req c W k, Den coreTable reg (rateF req c W k).toV (popObj M).toV =
        some (tv (decide (k < (byCallerIn M req c W).length))).toV) ∧
      (∀ e c (g : Form), g.usesDedup = false → ∀ w, evF g (reprSpec S perm n e c M) = some w →
        Den coreTable reg (Form.comp g (reprF S perm n e c)).toV (popObj M).toV = some w.toV) ∧
      (∀ x : Fact, x.2.length = 2 → ∀ e c,
        Den coreTable reg (reprF S perm n e c).toV (popObj (M ++ [x])).toV =
          some (reprSpec S perm n e c (M ++ [x])).toV) ∧
      (∀ Δ, WF Δ → (∀ e c, Den coreTable reg (reprF (extend S Δ) perm n e c).toV (popObj M).toV =
          some (reprSpec (extend S Δ) perm n e c M).toV) ∧
        (∀ S', admitExt S Δ M = some S' → validSpec S' M = validSpec S M)) := by
  intro M
  have hS := (readC?_sound hQ).2.2
  have hM : AllBin M := iter_allBin S.rules n _ h
  refine ⟨(app_from_facts_least reg Q S hQ n P I h).1, fun e c => represent_mu reg S hS perm n e c M hM,
    validate_mu reg S hS M hM, fun p q r a c hr hb => ((authorize_mu reg S p q r M hM).2 a c).2 hr hb,
    fun req c W k => rate_mu reg M hM req c W k,
    fun e c g hg w hw => transform_mu reg S hS perm n e c M hM g hg w hw,
    fun x hx e c => subscription reg S hS perm n e c M hM x hx,
    fun Δ hΔ => ⟨(closure_derivability reg S Δ hS hΔ perm n M hM).1, (closure_derivability reg S Δ hS hΔ perm n M hM).2.2.2⟩⟩

end Core
