import LambdaHost.Core.VisibilityProof
import LambdaHost.SemanticRoundTrip

/-!
The eight compact readings in SurfaceReadings share a binding. The first
five constrain a proposed view. Reflow starts from the generated view and
the two write laws quantify the input facts. A standalone visibility
sentence with its own explicit arguments is treated in VisibilityProof.

The reference formulas below use Surface directly. The translation uses
the grammar, the decoded predicates and their interpretations. Compare the
open formulas by reduction, keeping the ordered atoms as well. Otherwise
two different closed theorems could compare equal because both are true.
-/
namespace Core.Surface.English.ViewCorrespondence
open Verbalization (Tok)

inductive Claim where
  | roots | entries | selection | controls | layout | reflow | commit | following
deriving DecidableEq, Repr

def claims : List Claim :=
  [.roots, .entries, .selection, .controls, .layout, .reflow, .commit, .following]

def rule : Claim → Law
  | .roots => ⟨.initial, .canRead, [.root]⟩
  | .entries => ⟨.lists, .canRead, [.held, .typed]⟩
  | .selection => ⟨.selected, .canRead, [.held]⟩
  | .controls => ⟨.sees, .canRead, [.permitted]⟩
  | .layout => ⟨.layout, .diagram, [.regions, .ordered, .sized, .separated]⟩
  | .reflow => ⟨.after, .sees, []⟩
  | .commit => ⟨.commits, .validates, []⟩
  | .following => ⟨.following, .readableAfter, [.permittedAfter]⟩

theorem coverage : claims.map rule = laws := rfl

/-- The reference side is independent of the parser and its interpretation
of any atom. In particular the entry identifier ranges independently of
the currently selected identifier. -/
def specification (ds : Design) (P : List Fact) (q : Request) (v : View) : Claim → Prop
  | .roots => ∀ t, t ∈ v.roots ↔ mayRead q.caller P = true ∧
      ∃ s, (t, 0, s) ∈ SchemaView.ranking ds
  | .entries => ∀ t e, e ∈ v.entries t ↔ mayRead q.caller P = true ∧
      e ∈ (appPop q.machine P).holds ∧ nounName t ∈ typesIn q.machine.instOf P e
  | .selection => v.selected = some q.entity ↔
      mayRead q.caller P = true ∧ q.entity ∈ (appPop q.machine P).holds
  | .controls => ∀ k, shown v k ↔ mayRead q.caller P = true ∧ admissible ds P q k
  | .layout => SchemaView.Valid ds ∧ v.context.flatten = [.resources, .instances, .detail, .actions] ∧
      v.rows.map Layout.Placed.item = offers ds P q ∧
      Layout.Fits q.profile q.width 0 (Layout.extent q.profile q.measure (offers ds P q))
        q.measure v.rows
  | .reflow => ∀ p w m mode k,
      shown (present ds P { q with profile := p, width := w, measure := m, mode := mode }) k ↔
        shown (present ds P q) k
  | .commit => ∀ I, (step ds P I).2 = true ↔
      validSpec (schemaOf ds) (candidate ds P I) = true
  | .following => ∀ I k, shown (display ds P I q) k ↔
      mayRead q.caller (step ds P I).1 = true ∧ admissible ds (step ds P I).1 q k

def equivalence (x : Context) (v : View) (l : Law) : Prop :=
  holds x v l.head ↔ Visibility.conjunction (holds x v) l.first l.rest

/-- Close the variables of each reading in its own scope. Conformance
is required in the contract, so evaluate its decoded body. -/
def interpret (l : Law) (x : Context) (v : View) : Prop :=
  match l.head with
  | .initial => ∀ t, equivalence { x with typeName := t } v l
  | .lists => ∀ t e, equivalence { x with typeName := t, request.entity := e } v l
  | .sees => ∀ k, equivalence { x with control := k } v l
  | .layout => Visibility.conjunction (holds x v) l.first l.rest
  | .after => ∀ p w m mode k, equivalence
      { x with nextProfile := p, nextWidth := w, nextMeasure := m, nextMode := mode, control := k }
      (present x.design x.population x.request) l
  | .commits => ∀ I, equivalence { x with input := I } v l
  | .following => ∀ I k, equivalence { x with input := I, control := k } v l
  | _ => equivalence x v l

structure Meaning where
  atoms : Law
  formula : Context → View → Prop

def reference (c : Claim) : Meaning :=
  ⟨rule c, fun x v => specification x.design x.population x.request v c⟩

theorem agrees (c : Claim) : Meaning.mk (rule c) (interpret (rule c)) = reference c := by
  cases c <;> rfl

theorem layoutHead (x : Context) (v : View) :
    holds x v .layout = specification x.design x.population x.request v .layout := rfl

def identify (l : Law) : Option Claim := claims.find? fun c => rule c == l

def decode (s : List Tok) : Option Claim := (read s).bind identify
def encode (c : Claim) := say (rule c)

/-- The original corpus fixes the source domain before any decoding. -/
def admitted (s : List Tok) := s ∈ laws.map say

def translate (s : List Tok) : Option Meaning := do
  let l ← read s
  guard (l ∈ laws)
  return ⟨l, interpret l⟩

theorem exactReading (s : List Tok) (c : Claim) :
    decode s = some c ↔ read s = some (rule c) := by
  constructor
  · intro h
    obtain ⟨l, parsed, found⟩ := Option.bind_eq_some_iff.mp h
    rw [beq_iff_eq.mp (List.find?_some (p := fun c => rule c == l) found)]
    exact parsed
  · intro h
    rw [decode, h, Option.bind_some]
    cases c <;> decide

theorem roundTrip : Verbalization.SemanticRoundTrip decode encode admitted
    (fun _ => True) translate (some ∘ reference) := by
  constructor
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp (coverage.symm ▸ hl : l ∈ claims.map rule)
    refine ⟨c, (exactReading _ _).mpr (recover _), trivial, ?_⟩
    simp [translate, recover, hl, agrees, guard]
  · intro c _
    have h : c ∈ claims := by cases c <;> decide
    refine ⟨?_, (exactReading _ _).mpr (recover _)⟩
    rw [admitted, ← coverage, List.map_map]
    exact List.mem_map_of_mem h

/-- A grammatical law with a missing or changed premise cannot acquire
the interpretation of an existing claim merely by sharing its head. -/
theorem rejected (l : Law) : translate (say l) = none ↔ l ∉ laws := by
  by_cases h : l ∈ laws <;> simp [translate, recover, h, guard]

example : translate (say ⟨.sees, .canRead, []⟩) = none := (rejected _).mpr (by decide)

/-- Also compare the independent conjunction to the specification used
to evaluate real views. The behavior claims are valid for every input
and cannot repair a failed observation of the proposed view. -/
theorem characterizes (ds : Design) (P : List Fact) (q : Request) (v : View) :
    (∀ c, specification ds P q v c) ↔ SchemaView.Valid ds ∧ presentable ds P q v := by
  constructor
  · intro h
    obtain ⟨schema, regions, ordered, size⟩ := h .layout
    exact ⟨schema, h .roots, h .entries, h .selection, regions, h .controls, ordered, size⟩
  · rintro ⟨schema, roots, entries, selection, regions, controls, ordered, size⟩ c
    cases c with
    | roots => exact roots
    | entries => exact entries
    | selection => exact selection
    | controls => exact controls
    | layout => exact ⟨schema, regions, ordered, size⟩
    | reflow => exact fun p w m mode k => ((adapt ds P q p w m mode).2.2 k).symm
    | commit =>
      intro I
      simp only [step]
      split <;> simp_all
    | following => exact fun I k => visible ds (step ds P I).1 q k

/-- Check every source sentence, including the existence of a translation.
This statement uses the original collection of sentences in both directions. -/
theorem checked (x : Context) (v : View) :
    (∀ s ∈ laws.map say, ∃ m, translate s = some m ∧ m.formula x v) ↔
      SchemaView.Valid x.design ∧ presentable x.design x.population x.request v := by
  rw [← characterizes]
  constructor
  · intro h c
    obtain ⟨hs, _, eq⟩ := roundTrip.complete (o := c) trivial
    obtain ⟨m, hm, ok⟩ := h _ hs
    cases Option.some.inj (hm.symm.trans eq)
    exact ok
  · intro h s hs
    obtain ⟨c, _, _, eq⟩ := roundTrip.forward s hs
    exact ⟨reference c, eq, h c⟩

structure Correct : Prop where
  source : claims.map rule = laws
  exactLaw : ∀ s c, decode s = some c ↔ read s = some (rule c)
  correspondence : Verbalization.SemanticRoundTrip decode encode admitted
    (fun _ => True) translate (some ∘ reference)
  rejected : ∀ l, translate (say l) = none ↔ l ∉ laws
  definition : ∀ x v, holds x v .layout = specification x.design x.population x.request v .layout
  complete : ∀ x v, (∀ s ∈ laws.map say, ∃ m, translate s = some m ∧ m.formula x v) ↔
    SchemaView.Valid x.design ∧ presentable x.design x.population x.request v

theorem correct : Correct := ⟨coverage, exactReading, roundTrip, rejected, layoutHead, checked⟩

end Core.Surface.English.ViewCorrespondence
