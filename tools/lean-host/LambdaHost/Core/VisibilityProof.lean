import LambdaHost.Core.SurfaceReadings

/-!
Read the premises of a proof independently of its conclusion. All variables
are interpreted in one binding. In particular the View here is the generated
one, whereas English.accepts tests an arbitrary proposed view.
-/
namespace Core.Surface.English

/-- Substitute an equivalence inside a conjunction, retaining the other
conjuncts and their order. -/
def substitute (l : Law) : List Predicate → List Predicate
  | [] => []
  | p :: ps =>
    if p = l.head then l.first :: (l.rest ++ substitute l ps)
    else p :: substitute l ps

private theorem all_append (x : Context) (v : View) (as bs : List Predicate) :
    all x v (as ++ bs) ↔ all x v as ∧ all x v bs := by
  induction as with
  | nil => simp [all]
  | cons a as ih => simp only [List.cons_append, all, ih, and_assoc]

theorem substitute_iff {x : Context} {v : View} {l : Law} (h : meansAt x v l)
    (ps : List Predicate) : all x v (substitute l ps) ↔ all x v ps := by
  unfold meansAt premises at h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases e : p = l.head
    · simp only [e, substitute, ite_true, all, all_append, ih, h, and_assoc]
    · simp only [substitute, e, ite_false, all, ih]

/-- Every supplied step must discharge an actual predicate. -/
def expand : List Law → List Predicate → Option (List Predicate)
  | [], ps => some ps
  | l :: ls, ps =>
    if l.head ∈ ps then expand ls (substitute l ps) else none

theorem expand_iff {x : Context} {v : View} {ls : List Law}
    (valid : ∀ l ∈ ls, meansAt x v l) {ps qs : List Predicate}
    (h : expand ls ps = some qs) : all x v qs ↔ all x v ps := by
  induction ls generalizing ps with
  | nil => simp only [expand, Option.some.injEq] at h; rw [h]
  | cons l ls ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp valid
    rw [expand] at h
    split at h
    · exact (ih h₂ h).trans (substitute_iff h₁ _)
    · contradiction

/-- The library supplies a dependency order, the document selects the
lemmas. A duplicate or an unproved step fails the permutation check. -/
def inferLaw (library : List Law) (head : Predicate) (steps : List Law) : Option Law :=
  let selected := library.filter (fun l => decide (l ∈ steps))
  if steps.Perm selected then
    match expand selected [head] with
    | some (p :: ps) => some ⟨head, p, ps⟩
    | _ => none
  else none

theorem inferLaw_sound {x : Context} {v : View} {library : List Law}
    (valid : ∀ l ∈ library, meansAt x v l) {head : Predicate} {steps : List Law} {l : Law}
    (h : inferLaw library head steps = some l) : meansAt x v l := by
  unfold inferLaw at h
  dsimp only at h
  split at h
  · split at h
    · next p ps e =>
      cases h
      have eq := expand_iff (x := x) (v := v)
        (fun l hl => valid l (List.mem_filter.mp hl).1) e
      simpa only [meansAt, premises, all, and_true] using eq.symm
    · contradiction
  · contradiction

theorem inferLaw_perm {a b : List Law} (h : a.Perm b) (library : List Law) (p : Predicate) :
    inferLaw library p a = inferLaw library p b := by
  have same : (fun l => decide (l ∈ a)) = (fun l => decide (l ∈ b)) := by
    funext l
    simp only [h.mem_iff]
  have cond (ls : List Law) : a.Perm ls ↔ b.Perm ls :=
    ⟨fun k => h.symm.trans k, fun k => h.trans k⟩
  simp only [inferLaw, same, cond]

namespace Visibility

def visibility : Law := ⟨.visibleInRequest, .readableInRequest, [.admissibleInRequest]⟩

def lemmas : List Law :=
  [⟨.visibleInRequest, .row, []⟩, ⟨.row, .offered, []⟩,
   ⟨.offered, .readableInRequest, [.linked]⟩, ⟨.linked, .admissibleInRequest, []⟩]

/-- The goal itself is never a premise. Check the four equivalences
directly against the definitions and the two component theorems. -/
theorem justified (x : Context) : ∀ l ∈ lemmas, means x l := by
  intro l h
  simp only [lemmas, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · have reach : region x.control ∈ (panes x.request.mode).flatten := by
      cases x.request.mode <;> cases x.control <;> simp [region, panes]
    simp only [means, meansAt, premises, all, holds, shown, present, reach, true_and, and_true]
  · simp only [means, meansAt, premises, all, holds, present, Layout.recover, and_true]
  · simp only [means, meansAt, premises, all, holds, offers, and_true]
    cases mayRead x.request.caller x.population <;> simp
  · simp only [means, meansAt, premises, all, holds, admissible, and_true]
    exact Admissibility.allLinks_iff_adm ..

/-- Only the subject of the question is fixed. Supply the proof without
the conclusion and recover the right hand side from the decoded steps. -/
def derive (doc : List (List Verbalization.Tok)) : Option Law :=
  (readAll doc).bind (inferLaw lemmas .visibleInRequest)

theorem sound (x : Context) {doc l} (h : derive doc = some l) : means x l := by
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
  exact inferLaw_sound (justified x) e

theorem recoverProof {ls : List Law} (h : ls.Perm lemmas) :
    derive (ls.map say) = some visibility := by
  rw [derive, recoverAll, Option.bind_some, inferLaw_perm h]
  decide

/-- Only close a formula over four arguments when all of its atoms
are in that scope. For example an after-write atom needs a fifth input. -/
def inScope : Predicate → Bool
  | .visibleInRequest | .row | .offered | .linked | .readableInRequest | .admissibleInRequest => true
  | _ => false

def binding (ds : Design) (M : List Fact) (q : Request) (k : Admissibility.Control) : Context :=
  ⟨ds, M, [], q, k, [], q.profile, q.width, q.measure, q.mode⟩

/-- A nonempty conjunction has no extra trailing True in its Lean type. -/
def conjunction (f : Predicate → Prop) (p : Predicate) : List Predicate → Prop
  | [] => f p
  | a :: as => f p ∧ conjunction f a as

def proposition (l : Law) : Prop :=
  ∀ (ds : Design) (M : List Fact) (q : Request) (k : Admissibility.Control),
    let f := holds (binding ds M q k) (present ds M q)
    f l.head ↔ conjunction f l.first l.rest

def translate (claim : List Verbalization.Tok) : Option Prop := do
  let l ← read claim
  guard ((l.head :: l.first :: l.rest).all inScope)
  return proposition l

/-- Check that the compact contract and the explicit theorem say the same
thing on a generated view. This identity does not hold on arbitrary views. -/
theorem inContext (x : Context) :
    means x visibility ↔ means x ⟨.sees, .canRead, [.permitted]⟩ := Iff.rfl

/-- The type of the independent original theorem must elaborate directly
at the type translated from the English rule. -/
theorem original : proposition visibility := Core.Surface.visible

/-- The decoded conclusion, with exactly the four quantifiers of
Core.Surface.visible. No assumption on width, machine or grants. -/
theorem fromEnglish {doc} (h : derive doc = some visibility)
    (ds : Design) (M : List Fact) (q : Request) (k : Admissibility.Control) :
    shown (present ds M q) k ↔ mayRead q.caller M = true ∧ admissible ds M q k := by
  have law := sound (binding ds M q k) h
  simpa only [means, meansAt, visibility, premises, holds, all, and_true, binding] using law

/-- Require the statement and the independently inferred result to agree.
The statement is never supplied to the inference procedure. -/
def checkProof (claim : List Verbalization.Tok) (doc : List (List Verbalization.Tok)) : Bool :=
  read claim == some visibility && derive doc == some visibility

structure Correct : Prop where
  translated : translate (say visibility) = some
    (∀ (ds : Design) (M : List Fact) (q : Request) (k : Admissibility.Control),
      shown (present ds M q) k ↔ mayRead q.caller M = true ∧ admissible ds M q k)
  originalType : proposition visibility
  contract : ∀ x, means x visibility ↔ means x ⟨.sees, .canRead, [.permitted]⟩
  recovered : ∀ ls : List Law, ls.Perm lemmas → checkProof (say visibility) (ls.map say) = true
  interpreted : ∀ claim doc, checkProof claim doc = true →
    translate claim = some (proposition visibility) ∧ derive doc = some visibility ∧
      ∀ (ds : Design) (M : List Fact) (q : Request) (k : Admissibility.Control),
        shown (present ds M q) k ↔ mayRead q.caller M = true ∧ admissible ds M q k

theorem correct : Correct := by
  refine ⟨?_, original, inContext, ?_, ?_⟩
  · rw [translate, recover]
    rfl
  · intro ls h
    simp [checkProof, recover, recoverProof h]
  · intro claim doc h
    simp only [checkProof, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨by rw [translate, h.1]; rfl, h.2, fromEnglish h.2⟩

end Visibility
end Core.Surface.English
