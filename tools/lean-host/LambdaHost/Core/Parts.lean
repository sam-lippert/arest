import LambdaHost.Core.ChangeItems
import LambdaHost.Core.Check
import LambdaHost.Core.Close

/-! # Definitions formed from parts

The model of an app holds every rule of it, and the check of a store every constraint. Each rule and each constraint is
a definition of its own there, named by the number of all that it is formed from, and the whole calls them by name. So
where one rule changes, its own definitions are formed and the list of the names, and every other part stands as the
compile before wrote it (Kept).

A table that gives each name the meaning of its part gives the whole the meaning that it has with the parts in their
places (model_called, checks_called). -/
namespace Core.Parts
open Mu Algebra

/-! ## A form means what its parts mean -/

section same
variable {defs : Defs} {reg : Reg}

/-- Two forms that have one meaning. -/
def Same (defs : Defs) (reg : Reg) (f g : Form) : Prop := Den defs reg f.toV = Den defs reg g.toV

variable (hb : Base defs)
include hb

theorem same_comp {f f' g g' : Form} (hf : Same defs reg f f') (hg : Same defs reg g g') :
    Same defs reg (.comp f g) (.comp f' g') := by
  funext x
  simp only [Same, Form.toV] at *
  rw [Den_comp2 hb, Den_comp2 hb, hf, hg]

theorem same_pair {f f' g g' : Form} (hf : Same defs reg f f') (hg : Same defs reg g g') :
    Same defs reg (.pair f g) (.pair f' g') := by
  funext x
  simp only [Same, Form.toV] at *
  rw [show V.q #[V.s "CONS", f.toV, g.toV] = form "CONS" [f.toV, g.toV] from rfl,
    show V.q #[V.s "CONS", f'.toV, g'.toV] = form "CONS" [f'.toV, g'.toV] from rfl, Den_cons reg hb, Den_cons reg hb]
  simp only [List.mapM_cons, hf, hg]

theorem same_cond {p f f' g : Form} (hf : Same defs reg f f') : Same defs reg (.cond p f g) (.cond p f' g) := by
  funext x
  simp only [Same, Form.toV] at *
  rw [show V.q #[V.s "COND", p.toV, f.toV, g.toV] = form "COND" [p.toV, f.toV, g.toV] from rfl,
    show V.q #[V.s "COND", p.toV, f'.toV, g.toV] = form "COND" [p.toV, f'.toV, g.toV] from rfl,
    Den_cond defs reg hb.cond, Den_cond defs reg hb.cond, hf]

theorem same_listF {α : Type} {f g : α → Form} : ∀ {xs : List α}, (∀ x ∈ xs, Same defs reg (f x) (g x)) →
    Same defs reg (listF (xs.map f)) (listF (xs.map g))
  | [], _ => rfl
  | x :: _, h => same_comp hb rfl (same_pair hb (h x List.mem_cons_self)
      (same_listF fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem same_catF {α : Type} {f g : α → Form} : ∀ {xs : List α}, (∀ x ∈ xs, Same defs reg (f x) (g x)) →
    Same defs reg (catF (xs.map f)) (catF (xs.map g))
  | [], _ => rfl
  | x :: _, h => same_comp hb rfl (same_pair hb (h x List.mem_cons_self)
      (same_catF fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- A composition means what its members mean. -/
theorem same_composed {fs gs : List V} (h : fs.map (Den defs reg) = gs.map (Den defs reg)) :
    Den defs reg (form "COMP" fs) = Den defs reg (form "COMP" gs) := by
  funext x
  rw [Den_comp defs reg hb.comp, Den_comp defs reg hb.comp, compL_means defs reg fs gs h x]

end same

/-! ## The model -/

/-- What stands for a rule in the first round of a closing, what in each round after it, and what for an aggregate. -/
structure Places where
  lacks : Join.JRule → Form
  asks : Join.JRule → Form
  adds : Agg.ARule → Form

/-- A round's question to a rule: what it derives that the population lacks (lacks), where the round before added a fact
of a fact type that it reads. -/
def askedBy (lacks : Form) (r : Join.JRule) : Form := .cond (touchF r) (.comp lacks (.sel 1)) (.const (.q []))

/-- The parts themselves. -/
def said : Places where
  lacks := lacksRF
  asks r := askedBy (lacksRF r) r
  adds a := .comp (Agg.aggF a) (.comp (legFactsF a.jr) (.sel 2))

/-- A population beside the derived facts that it lacks (withFreshF). -/
def firstF (p : Places) (R : List Join.JRule) : Form := .pair (.prim "id") (.comp (catF (R.map p.lacks)) sourceF)

/-- A round's answer: the grown population beside the derived facts that it lacks (freshQF). -/
def nextF (p : Places) (R : List Join.JRule) : Form :=
  .pair (.sel 1) (.comp (catF (R.map p.asks)) (.pair (.comp sourceF (.sel 1)) (.comp typesF (.sel 2))))

/-- closeV, with these places. -/
def close (p : Places) (R : List Join.JRule) : V :=
  form "COMP" [(Form.sel 1).toV,
    form "WHILE" [pendingF.toV, form "COMP" [(nextF p R).toV, (Form.pair addF (.sel 2)).toV]], (firstF p R).toV]

/-- aggStepF, with these places. -/
def folds (p : Places) (A : List Agg.ARule) : Form :=
  .comp (.prim "concat") (.comp (.comp (.prim "apndl") (.pair (.sel 1) (listF (A.map p.adds)))) (.pair (.prim "id") sourceF))

/-- stratAV, with these places. -/
def stratum (p : Places) (q : List Join.JRule × List Agg.ARule) : V :=
  if q.2.isEmpty then close p q.1 else form "COMP" [close p q.1, (folds p q.2).toV]

/-- closeStrataAV, with these places. -/
def model (p : Places) : List (List Join.JRule × List Agg.ARule) → V
  | [] => .s "id"
  | [q] => stratum p q
  | q :: r :: rest => form "COMP" [model p (r :: rest), stratum p q]

theorem model_said : ∀ qs, model said qs = closeStrataAV qs
  | [] => rfl
  | [_] => rfl
  | _ :: r :: rest => by
    rw [model, model_said (r :: rest)]
    rfl

section model
variable {defs : Defs} {reg : Reg} (hb : Base defs) (hw : defs["WHILE"]? = none) {p q : Places}
include hb

theorem close_same (hw : defs["WHILE"]? = none) {R : List Join.JRule} (h1 : ∀ r ∈ R, Same defs reg (p.lacks r) (q.lacks r))
    (h2 : ∀ r ∈ R, Same defs reg (p.asks r) (q.asks r)) : Den defs reg (close p R) = Den defs reg (close q R) := by
  have first : Den defs reg (firstF p R).toV = Den defs reg (firstF q R).toV :=
    same_pair hb rfl (same_comp hb (same_catF hb h1) rfl)
  have next : Den defs reg (nextF p R).toV = Den defs reg (nextF q R).toV :=
    same_pair hb rfl (same_comp hb (same_catF hb h2) rfl)
  have round : Den defs reg (form "COMP" [(nextF p R).toV, (Form.pair addF (.sel 2)).toV]) =
      Den defs reg (form "COMP" [(nextF q R).toV, (Form.pair addF (.sel 2)).toV]) :=
    same_composed hb (by simp only [List.map_cons, List.map_nil, next])
  exact same_composed hb (by simp only [List.map_cons, List.map_nil, first,
    Den_while_congr defs reg hw (p₁ := pendingF.toV) rfl round])

theorem stratum_same (hw : defs["WHILE"]? = none) {s : List Join.JRule × List Agg.ARule}
    (h1 : ∀ r ∈ s.1, Same defs reg (p.lacks r) (q.lacks r)) (h2 : ∀ r ∈ s.1, Same defs reg (p.asks r) (q.asks r))
    (h3 : ∀ a ∈ s.2, Same defs reg (p.adds a) (q.adds a)) :
    Den defs reg (stratum p s) = Den defs reg (stratum q s) := by
  have hc := close_same hb hw h1 h2
  unfold stratum
  split
  · exact hc
  · refine same_composed hb ?_
    have ha : Same defs reg (folds p s.2) (folds q s.2) := same_comp hb rfl (same_comp hb (same_comp hb rfl
      (same_pair hb rfl (same_listF hb h3))) rfl)
    simp only [List.map_cons, List.map_nil, hc, show Den defs reg (folds p s.2).toV = _ from ha]

/-- A model whose parts mean the same means the same. -/
theorem model_same (hw : defs["WHILE"]? = none) : ∀ {qs : List (List Join.JRule × List Agg.ARule)},
    (∀ s ∈ qs, (∀ r ∈ s.1, Same defs reg (p.lacks r) (q.lacks r) ∧ Same defs reg (p.asks r) (q.asks r)) ∧
      ∀ a ∈ s.2, Same defs reg (p.adds a) (q.adds a)) → Den defs reg (model p qs) = Den defs reg (model q qs)
  | [], _ => rfl
  | [s], h => have h := h s List.mem_cons_self
    stratum_same hb hw (fun r hr => (h.1 r hr).1) (fun r hr => (h.1 r hr).2) h.2
  | s :: t :: rest, h => by
    have hs := h s List.mem_cons_self
    have one := stratum_same hb hw (fun r hr => (hs.1 r hr).1) (fun r hr => (hs.1 r hr).2) hs.2
    have others := model_same hw (qs := t :: rest) fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact same_composed hb (by simp only [List.map_cons, List.map_nil, one, others])

end model

/-! ## The checks -/

/-- A constraint with all that its check is formed from: of a join, the join as it reads the facts, the literal facts
that it reads, and the violations that it has over no facts. -/
inductive Check where
  | once (ft : String) (ks : List Nat)
  | must (plays : List (String × Nat)) (ft : String) (k : Nat)
  | test (r : Join.JRule) (lits : List Fact) (ever : List Fact)
  | apart (head : String) (ks : List Nat) (r : Join.JRule) (ever : List (List String × List String))
  | within (a b : Join.JRule) (ever : List Fact)
deriving Hashable

/-- Its check over a table as heldF keys it, where a join reads the facts of a value under it or not. -/
def Check.form (v : Bool) : Check → Form
  | .once ft ks => ucKF ft ks (onF (.sel 1) rdK)
  | .must plays ft k => mcKF plays ft k (onF (.sel 1) rdK)
  | .test r lits ever => lessF (JoinForm.compileJR r (litRd lits (if v then rdV else onF (.sel 1) rdK))) (ever.map Fact.obj)
  | .apart head ks r ever => lessF (xucKF head ks r (if v then rdV else onF (.sel 1) rdK)) (ever.map pairObj)
  | .within a b ever => lessF (subKF (a, b) (if v then rdV else onF (.sel 1) rdK)) (ever.map Fact.obj)

/-- A schema's constraints, in the order that violLSpec lists them. -/
def checks (S : CSchema) (ik : String) : List Check :=
  let re := if byValueB S ik then ruleByValue ik else id
  (S.ucs.map fun u => .once u.1 u.2) ++ (S.mcs.map fun m => .must m.1 m.2.1 m.2.2) ++
    (S.tests.map fun q => .test (re q) (litsFor S (re q)) (Join.derive (withLits (litsFor S q) []) q)) ++
    (S.xucs.map fun x => .apart x.head (xucKs x) (re x) (ucSpec (Join.derive [] x) x.head (xucKs x))) ++
    S.subs.map fun s => .within (re s.1) (re s.2) (subViol [] s)

/-- The check of a store is the list of its constraints' checks. -/
theorem checks_all (S : CSchema) (ik : String) :
    checkAllF S ik = listF ((checks S ik).map (Check.form (byValueB S ik))) := by
  simp only [checkAllF, checkAtF, checkLF, checks, List.map_append, List.map_map, Function.comp_def, Check.form, testRF,
    List.append_assoc]

/-! ## The parts by their names -/

/-- A part's name: what it is for, the fact type that it is of, and the number of what it is formed from. -/
def partName (kind of_ : String) (n : UInt64) : String := kind ++ (" " ++ of_ ++ " " ++ hex n)

def Check.of : Check → String
  | .once ft _ | .must _ ft _ | .apart ft .. => ft
  | .test r .. | .within r .. => r.head

def lacksName (r : Join.JRule) : String := partName "lacks" r.head (hash r)
def asksName (r : Join.JRule) : String := partName "asks" r.head (hash r)
def addsName (a : Agg.ARule) : String := partName "adds" a.head (hash a)
def Check.name (v : Bool) (c : Check) : String := partName "breaks" c.of (hash (v, c))

/-- The parts called by their names. -/
def called : Places where
  lacks r := .prim (lacksName r)
  asks r := .prim (asksName r)
  adds a := .prim (addsName a)

/-- What a part's definitions are formed from. -/
inductive Part where
  | rule (r : Join.JRule)
  | fold (a : Agg.ARule)
  | check (v : Bool) (c : Check)
deriving Hashable

def Part.definitions : Part → List (String × (Unit → V))
  | .rule r => [(lacksName r, fun _ => (lacksRF r).toV), (asksName r, fun _ => (askedBy (.prim (lacksName r)) r).toV)]
  | .fold a => [(addsName a, fun _ => (said.adds a).toV)]
  | .check v c => [(c.name v, fun _ => (c.form v).toV)]

/-- The parts of a schema's model. -/
def ofModel (S : CSchema) : List Part := S.rules.map .rule ++ S.aggs.map .fold

def partsOf (v : Bool) (cs : List Check) : List Part := cs.map (.check v)

/-- The parts of the check of a store. -/
def ofChecks (S : CSchema) (ik : String) : List Part := partsOf (byValueB S ik) (checks S ik)

def callsOf (v : Bool) (cs : List Check) : Form := listF (cs.map fun c => .prim (c.name v))

/-- checkAllF, each constraint's check called by its name. -/
def checksCalled (S : CSchema) (ik : String) : Form := callsOf (byValueB S ik) (checks S ik)

private theorem primV_part {kind : String} (h : kind.toList.head? ∈ [some 'l', some 'a', some 'b']) (of_ : String)
    (n : UInt64) : primV (partName kind of_ n) = .s (partName kind of_ n) := by
  have ne : ∀ s : String, s.toList.head? ∈ [some 'v', some 'c', some 'm', some 'd'] → partName kind of_ n ≠ s := by
    intro s hs e
    have e := congrArg (fun s : String => s.toList.head?) e
    simp only [partName, String.toList_append] at e
    cases hk : kind.toList with
    | nil => simp [hk] at h
    | cons c cs =>
      simp only [hk, List.cons_append, List.head?_cons] at e h
      rw [← e] at hs
      simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at h hs
      rcases h with rfl | rfl | rfl <;> simp at hs
  rw [primV_of (ne _ (by decide)), primName] <;> exact ne _ (by decide)

/-- A table that gives each definition of some parts its meaning. -/
def Held (defs : Defs) (reg : Reg) (ps : List Part) : Prop :=
  ∀ p ∈ ps, ∀ d ∈ p.definitions, Den defs reg (.s d.1) = Den defs reg (d.2 ())

section called
variable {defs : Defs} {reg : Reg} (hb : Base defs)
include hb

/-- **The model that calls its parts by name is the model.** -/
theorem model_called (hw : defs["WHILE"]? = none) {S : CSchema} (h : Held defs reg (ofModel S)) :
    Den defs reg (model called (strataA S)) = Den defs reg (closeStrataAV (strataA S)) := by
  rw [← model_said]
  refine model_same hb hw fun s hs => ⟨fun r hr => ?_, fun a ha => ?_⟩
  · have hm : Part.rule r ∈ ofModel S := List.mem_append_left _ (List.mem_map_of_mem ((mem_strataA hs).1 r hr))
    have one : Same defs reg (.prim (lacksName r)) (lacksRF r) := by
      have := h _ hm _ List.mem_cons_self
      rw [Same, Form.toV, lacksName, primV_part (by decide)]
      exact this
    refine ⟨one, ?_⟩
    have := h _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self)
    show Den defs reg (primV (asksName r)) = _
    rw [asksName, primV_part (by decide)]
    exact this.trans (same_cond hb (same_comp hb one rfl))
  · have := h _ (List.mem_append_right _ (List.mem_map_of_mem ((mem_strataA hs).2 a ha))) _ List.mem_cons_self
    show Den defs reg (primV (addsName a)) = _
    rw [addsName, primV_part (by decide)]
    exact this

/-- **The check that calls its parts by name is the check.** -/
theorem checks_called {S : CSchema} {ik : String} (h : Held defs reg (ofChecks S ik)) :
    Same defs reg (checksCalled S ik) (checkAllF S ik) := by
  rw [checks_all, checksCalled, callsOf]
  refine same_listF hb fun c hc => ?_
  have := h _ (List.mem_map_of_mem hc) _ List.mem_cons_self
  rw [Same, Form.toV, Check.name, primV_part (by decide)]
  exact this

end called
end Core.Parts
