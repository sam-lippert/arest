import LambdaHost.Core.Bootstrap
import LambdaHost.Core.DomainKeys
import LambdaHost.Core.ConstraintMeaning
import LambdaHost.Core.GuardMeaning
import LambdaHost.Core.DesignReadings
import LambdaHost.Core.KernelReadings

/-!
The host takes fixed relations and ordered parameters as inputs. The
metamodel supplies the readings, including objectifications and alternates.
Validate those interfaces against an independently supplied design. A
program helper, a name in a proof and a relation are different things.
-/
namespace Core.DomainMeaning
open ReadingMeaning (Entry)
open Verbalization (Segmenter)

def signature (e : Entry) : DomainKeys.Entry :=
  (e.key, e.players.map (" ".intercalate ·), " ".intercalate e.phrase.words)

/-- A name must resolve to exactly one primary. It must take the
expected players in the expected order, with the actual predicate. -/
def matchesKey (es : List Entry) (d : DomainKeys.Entry) : Bool :=
  match es.filter (fun e => e.key == d.1 && e.placement.isNone) with
  | [e] => signature e == d
  | _ => false

def missing (es : List Entry) :=
  DomainKeys.entries.filter (fun d => !matchesKey es d)

theorem found {es : List Entry} {d : DomainKeys.Entry} (h : matchesKey es d) :
    ∃ e ∈ es, e.placement = none ∧ signature e = d := by
  unfold matchesKey at h
  split at h
  · rename_i e he
    have hm : e ∈ es.filter (fun a => a.key == d.1 && a.placement.isNone) :=
      he.symm ▸ List.mem_cons_self
    simp only [List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
    exact ⟨e,hm.1,hm.2.2,beq_iff_eq.mp h⟩
  · contradiction

/-- This obligation is on the AREST metamodel package. Other applications
can have different vocabularies and need only the generic check. -/
def guards (objs : List Verbalization.Obj) : Bool :=
  let ds := namedOf objs
  Serve.Guard.Meaning.bindings.all fun p => ftKeyIn ds p.1 == some p.2

def audit (S : Segmenter) (objs : List Verbalization.Obj) (m : Bootstrap.Model) : Bool :=
  ReadingMeaning.checked S objs m && guards objs &&
    (ConstraintMeaning.inspect S objs).isEmpty &&
    ((ReadingMeaning.declarations objs).any fun es => (missing es).isEmpty)

/-- A host operation querying the supplied arguments in order has precisely
the truth conditions of the English fact, for any application population. -/
def Bound (S : Segmenter) (objs : List Verbalization.Obj) (es : List Entry)
    (d : DomainKeys.Entry) : Prop :=
  ∃ e ∈ es, e.placement = none ∧ signature e = d ∧
    ∀ vs : List String, vs.length = e.width →
      instanceOf objs (.fact e.phrase vs) = some (d.1,vs) ∧
      e.read S (e.words vs) = some (d.1,vs) ∧
      ∀ P, e.source (e.words vs) P ↔ vs ∈ ofType P d.1

theorem bound {S : Segmenter} {objs : List Verbalization.Obj} {m : Bootstrap.Model}
    (h : ReadingMeaning.checked S objs m) {es : List Entry} (hd : ReadingMeaning.declarations objs = some es)
    {d : DomainKeys.Entry} (ok : matchesKey es d) : Bound S objs es d := by
  obtain ⟨e,he,hp,rfl⟩ := found ok
  have a := ReadingMeaning.agreement S objs m h
  obtain ⟨_,hx,eq⟩ := a.exactInventory
  cases Option.some.inj (hd.symm.trans hx)
  refine ⟨e,he,hp,rfl,?_⟩
  intro vs hv
  have rt := a.meanings e (eq ▸ List.mem_append_left _ he)
  have r := rt.complete (o := (e.key,vs)) ⟨rfl,hv⟩
  simp only [Entry.say, Entry.inWords, hp] at r
  exact ⟨(a.executable _ hd e he vs hv).symm.trans r.2.1, r.2.1,
    fun P => Iff.of_eq (congrFun r.2.2 P)⟩

structure Covered (S : Segmenter) (objs : List Verbalization.Obj) (m : Bootstrap.Model) : Prop where
  schema : ReadingMeaning.Agreement S objs m
  host : ∃ es, ReadingMeaning.declarations objs = some es ∧ ∀ d ∈ DomainKeys.entries, Bound S objs es d
  constraints : ConstraintMeaning.inspect S objs = []
  guardKeys : Serve.Guard.Meaning.Bound objs
  permitted : ∀ P tr ev, Serve.Guard.permits P tr ev = true ↔ Serve.Guard.Meaning.allows objs P tr ev

theorem covered {S : Segmenter} {objs : List Verbalization.Obj} {m : Bootstrap.Model}
    (h : audit S objs m) : Covered S objs m := by
  simp only [audit, guards, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    ← ftKey_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hs,hg⟩,hc⟩,hd⟩ := h
  refine ⟨ReadingMeaning.agreement S objs m hs, ?_, hc, hg, Serve.Guard.Meaning.passage hg⟩
  cases he : ReadingMeaning.declarations objs with
  | none => simp [he] at hd
  | some es =>
    refine ⟨es,rfl,fun d hm => bound hs he ?_⟩
    simp [he, missing, List.filter_eq_nil_iff] at hd
    exact hd d.1 d.2.1 d.2.2 hm

/-- Only use this at a relation argument. An arbitrary String in a proof
can just as well be an example value. Never guess a relation from the
spelling of a Lean name, or reduce arbitrary functions to a predicate. -/
def keyAt (env : Lean.Environment) : Lean.Expr → Option String
  | .lit (.strVal key) => some key
  | .const n [] => do
    let some (.defnInfo d) := env.find? n | none
    let .lit (.strVal key) := d.value | none
    return key
  | _ => none

def query (env : Lean.Environment) (s : KernelReadings.Reading)
    (vs : List String) (P : List Fact) : Prop :=
  match KernelReadings.interpret s with
  | .term x => ∃ k, keyAt env x = some k ∧ (k,vs) ∈ P
  | _ => False

/-- A named relation key or an inline key can occur in any theorem.
Compare its recovered expression with the independently parsed predicate
at each binding, including populations that do not satisfy the model. -/
theorem symbol {S : Segmenter} {objs : List Verbalization.Obj} {m : Bootstrap.Model}
    (h : audit S objs m) (env : Lean.Environment) (x : Lean.Expr)
    (d : DomainKeys.Entry) (hd : d ∈ DomainKeys.entries) (hx : keyAt env x = some d.1) :
    ∃ e ∈ ReadingMeaning.stored m, signature e = d ∧ e.placement = none ∧
      ∀ vs : List String, vs.length = e.width → ∀ P,
        e.source (e.words vs) P ↔ query env (KernelReadings.express x) vs P := by
  have a := covered h
  obtain ⟨es,he,all⟩ := a.host
  obtain ⟨e,mem,hp,sig,ok⟩ := all d hd
  obtain ⟨_,hs,eq⟩ := a.schema.exactInventory
  cases Option.some.inj (he.symm.trans hs)
  refine ⟨e,eq ▸ List.mem_append_left _ mem,sig,hp,?_⟩
  intro vs len P
  rw [(ok vs len).2.2]
  simp [query, KernelReadings.complete, hx, mem_ofType]

structure Correct : Prop where
  vocabulary : ReadingMeaning.Correct
  qualifier : ∀ ds q a p adj b t,
    DesignReadings.qualify ds q a p adj b t ≠ .quantified q a p adj b t →
    qReading a p adj b t ∉ ds ∧ qReading a (p ++ adj) [] b t ∈ ds ∧
      DesignReadings.qualify ds q a p adj b t = .quantified q a (p ++ adj) [] b t
  constraints : ConstraintMeaning.Correct
  guards : Serve.Guard.Meaning.Correct
  publication : ∀ {objs stored b cs}, Bootstrap.fromReadings objs cs stored = .ok (some b) →
    ∀ S, (∀ e ∈ ReadingMeaning.stored b.model, Verbalization.wfB S e.phrase) →
      ReadingMeaning.Agreement S objs b.model
  metamodel : ∀ {S objs m}, audit S objs m → Covered S objs m
  relation : ∀ {S objs m}, audit S objs m → ∀ env x d, d ∈ DomainKeys.entries →
    keyAt env x = some d.1 →
    ∃ e ∈ ReadingMeaning.stored m, signature e = d ∧ e.placement = none ∧
      ∀ vs : List String, vs.length = e.width → ∀ P,
        e.source (e.words vs) P ↔ query env (KernelReadings.express x) vs P

theorem correct : Correct :=
  ⟨ReadingMeaning.correct, DesignReadings.qualify_changed, ConstraintMeaning.correct, Serve.Guard.Meaning.correct,
    Bootstrap.fromReadings_meaning, covered, symbol⟩

end Core.DomainMeaning

