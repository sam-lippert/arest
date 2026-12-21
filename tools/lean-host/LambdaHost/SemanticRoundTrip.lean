import LambdaHost.Verbalization

/-!
The grammar's RoundTrip concerns the result of compilation. An idempotent
compiler can already have lost a premise before that comparison starts.
Here the meaning of the source is supplied separately, and the obligations
range over both the specified readings and the objects to be verbalized.

For a theorem the observable can include its open formula, binding and proof
tree. Comparing just the truth values of two already proved statements would
lose this information. Choose the observation before testing a translation.
-/
namespace Verbalization

universe u v w
variable {Sent : Type u} {Object : Type v} {Meaning : Type w}

/-- `read` includes compilation. The two domains are inputs to the contract:
an admitted sentence that fails to parse and a covered object with no reading
are both failures. Alternate sentences may have one canonical reading. -/
structure SemanticRoundTrip (read : Sent → Option Object) (say : Object → Sent)
    (admitted : Sent → Prop) (covered : Object → Prop)
    (source : Sent → Meaning) (target : Object → Meaning) : Prop where
  forward : ∀ s, admitted s →
    ∃ o, read s = some o ∧ covered o ∧ source s = target o
  backward : ∀ o, covered o → admitted (say o) ∧ read (say o) = some o

namespace SemanticRoundTrip
variable {read : Sent → Option Object} {say : Object → Sent}
  {admitted : Sent → Prop} {covered : Object → Prop}
  {source : Sent → Meaning} {target : Object → Meaning}
  {s s' : Sent} {o : Object}

theorem recover (rt : SemanticRoundTrip read say admitted covered source target)
    (ho : covered o) : read (say o) = some o :=
  (rt.backward o ho).2

theorem preserves (rt : SemanticRoundTrip read say admitted covered source target)
    (hs : admitted s) (hr : read s = some o) : source s = target o := by
  obtain ⟨p, hp, _, same⟩ := rt.forward s hs
  exact same.trans (congrArg target (Option.some.inj (hp.symm.trans hr)))

/-- A changed observation at even one binding refutes the contract. -/
theorem reject_loss (hs : admitted s) (hr : read s = some o) (loss : source s ≠ target o) :
    ¬ SemanticRoundTrip read say admitted covered source target :=
  fun rt => loss (rt.preserves hs hr)

theorem complete (rt : SemanticRoundTrip read say admitted covered source target)
    (ho : covered o) :
    admitted (say o) ∧ read (say o) = some o ∧ source (say o) = target o :=
  let hs := (rt.backward o ho).1
  ⟨hs, rt.recover ho, rt.preserves hs (rt.recover ho)⟩

/-- A primary reading may differ from the input. Its meaning must agree
with the original input and the same reading must be produced next time. -/
theorem idempotent (rt : SemanticRoundTrip read say admitted covered source target)
    (hs : admitted s) (hn : (read s).map say = some s') :
    (read s').map say = some s' ∧ source s' = source s := by
  obtain ⟨p, hp, hcov, he⟩ := rt.forward s hs
  rw [hp, Option.map_some] at hn
  cases Option.some.inj hn
  obtain ⟨_, hr, he'⟩ := rt.complete hcov
  exact ⟨by rw [hr]; rfl, he'.trans he.symm⟩

/-- Preserve the entire separately supplied enumeration, including repeats.
No filtering of failures, reordering, or equality of counts suffices. -/
theorem corpus (rt : SemanticRoundTrip read say admitted covered source target)
    (os : List Object) (coverage : ∀ o ∈ os, covered o) :
    (os.map say).mapM read = some os ∧ (os.map say).map source = os.map target := by
  induction os with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp coverage
    obtain ⟨_, hr, he⟩ := rt.complete head
    obtain ⟨reads, same⟩ := ih tail
    simp only [List.map_cons, List.mapM_cons, hr, reads, same, he]
    exact ⟨rfl, trivial⟩

/-- Specializing to the paper's parser and compiler recovers Proposition 1
when all successfully parsed sentences are among the source obligations. -/
theorem canonical {S A B : Type} {parse : S → Option A} {compile : A → B}
    {print : B → S} {inputs : S → Prop} {outputs : B → Prop}
    {left : S → Meaning} {right : B → Meaning}
    (rt : SemanticRoundTrip (fun r => (parse r).map compile) print inputs outputs left right)
    (total : ∀ r a, parse r = some a → inputs r) : RoundTrip parse compile print := by
  intro r a h
  obtain ⟨b, hb, hc, _⟩ := rt.forward r (total r a h)
  simp only [h, Option.map_some, Option.some.injEq] at hb
  subst b
  exact rt.recover hc

/-- Consequences for an arbitrary translation, independent of the choice
of grammar, theorem representation or meaning. -/
def Correct : Prop :=
  ∀ {S A B M : Type} (parse : S → Option A) (compile : A → B) (print : B → S)
    (inputs : S → Prop) (outputs : B → Prop) (left : S → M) (right : B → M),
    let decode := fun r => (parse r).map compile
    let contract := SemanticRoundTrip decode print inputs outputs left right
    (∀ s o, inputs s → decode s = some o → left s ≠ right o → ¬contract) ∧
    (contract →
      ((∀ s a, parse s = some a → inputs s) → RoundTrip parse compile print) ∧
      (∀ s t, inputs s → (decode s).map print = some t →
        (decode t).map print = some t ∧ left t = left s) ∧
      (∀ os : List B, (∀ o ∈ os, outputs o) →
        (os.map print).mapM decode = some os ∧ (os.map print).map left = os.map right))

theorem correct : Correct := by
  intro S A B M parse compile print inputs outputs left right decode contract
  exact ⟨fun _ _ hs hr loss => reject_loss hs hr loss,
    fun rt => ⟨canonical rt, fun _ _ => rt.idempotent, rt.corpus⟩⟩

end SemanticRoundTrip
end Verbalization
