import LambdaHost.Core.Csdp

/-!
Audit a whole design at the boundary of the proved FORML grammar. The input is
tokenized sentences with a fixed vocabulary. The result retains sentence order,
alternate readings, repeated facts and role positions. It makes no claim about
lexing arbitrary prose or interpreting Lean proof terms as fact types.
-/
namespace Core.DesignReadings
open Verbalization (Segmenter Tok parse verbalize wf)

abbrev Sentence := List Tok
abbrev Reading := Verbalization.Obj

/-- Keep the actual sentences rejected by this parser, including repeats. -/
def unparsed (S : Segmenter) (lines : List Sentence) : List Sentence :=
  lines.filter fun line => (parse S line).isNone

/-- Objects supplied by a producer may be outside the admitted vocabulary.
An object listed here calls for inspection under that vocabulary. -/
def outside (S : Segmenter) (objs : List Reading) : List Reading :=
  objs.filter fun o => !(wf S o)

/-- The two reports have different causes. An instance can pass the grammar
and still fail to identify a unique declared fact type and its players. -/
def audit (S : Segmenter) (objs : List Reading) : List Reading :=
  outside S objs ++ unreadOf objs

def replay (S : Segmenter) (objs : List Reading) : Option (List Reading) :=
  (objs.map verbalize).mapM (parse S)

/- A binary reading can put a qualifier in the predicate text before
the second noun. In "has some default Interaction Mode", the declaration
has "has default" as its text. Recover the existential on that noun.
Only a declared, unambiguous binary can license this alternative. -/
open Verbalization (Atom BReading Words)

/-- A qualifier can follow the quantifier in English even when it is
part of the predicate and no adjective is bound to the role. Prefer the
literal reading. Only a declared alternative can move the qualifier. -/
def qualify (ds : List BReading) (q : Verbalization.Quant) (a p adj b t : Words) : Reading :=
  if !adj.isEmpty && !ds.contains (qReading a p adj b t) && ds.contains (qReading a (p ++ adj) [] b t)
  then .quantified q a (p ++ adj) [] b t
  else .quantified q a p adj b t

theorem qualify_changed (ds : List BReading) (q : Verbalization.Quant) (a p adj b t : Words)
    (h : qualify ds q a p adj b t ≠ .quantified q a p adj b t) :
    qReading a p adj b t ∉ ds ∧ qReading a (p ++ adj) [] b t ∈ ds ∧
      qualify ds q a p adj b t = .quantified q a (p ++ adj) [] b t := by
  unfold qualify at *
  split <;> simp_all

def qualifiedSome (S : Segmenter) (declared : BReading → Bool) (ts : Sentence) : Option Atom :=
  match Verbalization.breakKw ts with
  | (pre, some (.someKw, post)) =>
    (Verbalization.words? pre).bind fun a =>
    (Verbalization.words? post).bind fun b =>
    (Verbalization.readingB S (a ++ b)).bind fun r =>
    match r.mids with
    | [(p, [], _)] =>
      if declared r && r.tail.isEmpty && r.head.length < a.length &&
        a.length < r.head.length + p.length then some ⟨r, [{}, {q := .some}]⟩ else none
    | _ => none
  | _ => none

/-- The alternate keeps the predicate and both role positions. -/
theorem qualified_role (S : Segmenter) (declared : BReading → Bool) (ts : Sentence) (atom : Atom)
    (h : qualifiedSome S declared ts = some atom) :
    declared atom.r = true ∧ atom.ts = [{}, {q := .some}] ∧
      ∃ a b : Words, Verbalization.readingB S (a ++ b) = some atom.r ∧
        atom.r.head.length < a.length := by
  unfold qualifiedSome at h
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨a, _, b, _, r, hr, h⟩ := h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  cases h
  exact ⟨hc.1.1.1, rfl, a, b, hr, hc.1.2⟩

/-- Only positive conjunctions here. A denial followed by another
clause about its witness needs a scoped existential, not a flat conjunction. -/
private def candidate (S : Segmenter) (declared : BReading → Bool) (ts : Sentence) : Option Reading := do
  guard (!ts.contains (.kw .notTrue) && !ts.contains (.kw .no))
  let (iff, head, body) ← Verbalization.breakConn ts
  let c ← Verbalization.parseAtom S head
  let (first, rest) := Verbalization.splitTok (.kw .andKw) body
  guard ((first :: rest).any fun t => (qualifiedSome S declared t).isSome)
  let as ← (first :: rest).mapM fun t =>
    (Verbalization.parseAtom S t).orElse fun _ => qualifiedSome S declared t
  return .drule iff c (as.map fun a => (false, a))

def qualifiedRule (S : Segmenter) (declared : BReading → Bool) (ts : Sentence) : Option Reading :=
  (candidate S declared ts).filter (wf S)

theorem qualified_replay (S : Segmenter) (declared : BReading → Bool) (ts : Sentence) (o : Reading)
    (h : qualifiedRule S declared ts = some o) : parse S (verbalize o) = some o := by
  exact Verbalization.parse_verbalize S o (Option.filter_eq_some_iff.mp h).2

/-- Discarding a rejected sentence before checking the design would make
replay speak only for the surviving subset. -/
theorem source (S : Segmenter) (lines : List Sentence) :
    unparsed S lines = [] ↔ lines.mapM (parse S) = some (lines.filterMap (parse S)) := by
  induction lines with
  | nil => simp [unparsed]
  | cons line lines ih =>
    cases h : parse S line with
    | none => simp [List.mapM_cons, h, unparsed]
    | some o =>
      have tail : unparsed S (line :: lines) = unparsed S lines := by simp [unparsed, h]
      rw [tail, ih, List.mapM_cons, List.filterMap_cons, h]
      cases lines.mapM (parse S) <;> simp

theorem replay_iff (S : Segmenter) (objs : List Reading) :
    replay S objs = some objs ↔ outside S objs = [] := by
  induction objs with
  | nil => simp [outside, replay]
  | cons o objs ih =>
    simp only [replay, outside] at *
    rw [List.map_cons, List.mapM_cons, List.filter_cons]
    by_cases h : wf S o = true
    · simp only [Verbalization.parse_verbalize S o h, h, Bool.not_true, Bool.false_eq_true, ite_false, ← ih]
      cases (objs.map verbalize).mapM (parse S) <;> simp
    · apply iff_of_false _ (by simp [h])
      intro hp
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨xs, _, he⟩ := Option.bind_eq_some_iff.mp hs
      have e : x = o := (List.cons.inj (Option.some.inj he)).1
      exact h (e ▸ Verbalization.wf_of_parse S hx)

/-- The paper's canonicalization hypothesis for the complete sequence. -/
theorem roundTrip (S : Segmenter) :
    Verbalization.RoundTrip (fun lines : List Sentence => lines.mapM (parse S)) id
      (fun objs => objs.map verbalize) := by
  intro lines objs h
  change lines.mapM (parse S) = some objs at h
  change (replay S objs).map id = some objs
  rw [Option.map_id, id_eq, replay_iff, outside, List.filter_eq_nil_iff]
  induction lines generalizing objs with
  | nil => simp at h; simp [h]
  | cons line lines ih =>
    rw [List.mapM_cons] at h
    obtain ⟨o, ho, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, he⟩ := Option.bind_eq_some_iff.mp hs
    have eq : o :: rest = objs := Option.some.inj he
    rw [← eq]
    exact List.forall_mem_cons.mpr ⟨by simp [Verbalization.wf_of_parse S ho], ih rest hr⟩

/-- A clean audit requires both lossless canonical English and a primary
fact for each example. A syntactically valid but unresolved example fails. -/
theorem audit_iff (S : Segmenter) (objs : List Reading) :
    audit S objs = [] ↔ replay S objs = some objs ∧
      ∀ r vs, Verbalization.Obj.fact r vs ∈ objs →
        ∃ f, instanceOf objs (.fact r vs) = some f ∧ f ∈ factsOf objs := by
  rw [audit, List.append_eq_nil_iff, replay_iff]
  apply and_congr_right
  intro _
  constructor
  · intro clean r vs h
    exact (read_or_unread h).resolve_right (by simp [clean])
  · intro every
    apply List.filter_eq_nil_iff.mpr
    intro o ho
    cases o <;> try simp
    rename_i r vs
    obtain ⟨f, hf, _⟩ := every r vs ho
    simp [hf]

/-- Pure projections include the fact population, schema, ranked diagram
and generated controls for fixed host replies. -/
theorem project (S : Segmenter) (objs : List Reading) (h : audit S objs = [])
    {α : Type} (f : List Reading → α) : (replay S objs).map f = some (f objs) := by
  rw [((audit_iff S objs).mp h).1, Option.map_some]

structure Correct : Prop where
  qualifier : ∀ S declared ts atom, qualifiedSome S declared ts = some atom →
    declared atom.r = true ∧ atom.ts = [{}, {q := .some}] ∧
      ∃ a b : Words, Verbalization.readingB S (a ++ b) = some atom.r ∧ atom.r.head.length < a.length
  alternate : ∀ S declared ts o, qualifiedRule S declared ts = some o → parse S (verbalize o) = some o
  complete : ∀ S lines, unparsed S lines = [] ↔ lines.mapM (parse S) = some (lines.filterMap (parse S))
  canonical : ∀ S, Verbalization.RoundTrip (fun lines : List Sentence => lines.mapM (parse S)) id
    (fun objs => objs.map verbalize)
  inspection : ∀ S objs, audit S objs = [] ↔ replay S objs = some objs ∧
    ∀ r vs, Verbalization.Obj.fact r vs ∈ objs →
      ∃ f, instanceOf objs (.fact r vs) = some f ∧ f ∈ factsOf objs
  invariant : ∀ S objs, audit S objs = [] → ∀ {α : Type} (f : List Reading → α),
    (replay S objs).map f = some (f objs)

theorem correct : Correct := ⟨qualified_role, qualified_replay, source, roundTrip, audit_iff, project⟩

/- The same English sentence still parses if its fact type is missing.
   Only the complete design lets the example contribute to the population. -/
private def vocabulary := Verbalization.vocabulary [["Region"], ["MonoView"]]
private def belongs : Verbalization.BReading :=
  ⟨["Region"], [(["belongs", "to"], [], ["MonoView"])], []⟩
private def region : Reading := .fact belongs ["detail", "browser"]

example : verbalize region = [.word "Region", .lit "detail", .word "belongs", .word "to",
    .word "MonoView", .lit "browser"] := rfl

example : replay vocabulary [region] = some [region] ∧ audit vocabulary [region] = [region] :=
  ⟨(replay_iff _ _).mpr (by decide), by decide⟩

example : let design : List Reading := [.factType belongs false, region, region]
    (replay vocabulary design).map factsOf = some (factsOf design) :=
  project vocabulary _ (by decide) factsOf

example : outside vocabulary [.fact belongs ["detail"]] = [.fact belongs ["detail"]] := by decide

example : unparsed vocabulary [verbalize region, [], verbalize region, []] = [[], []] := by decide

private def hasMode := Verbalization.bin ["MonoView"] ["has","default"] ["Interaction","Mode"]
private def mode := Verbalization.vocabulary [["MonoView"], ["Interaction","Mode"]]
private def sourceMode : Sentence := [.word "MonoView", .word "has", .kw .someKw, .word "default",
  .word "Interaction", .word "Mode"]

#guard qualifiedSome mode (· == hasMode) sourceMode == some ⟨hasMode, [{}, {q := .some}]⟩
#guard qualifiedSome mode (fun _ => false) sourceMode == none
#guard qualifiedRule mode (· == hasMode) ([.word "MonoView", .word "appears", .kw .ifKw] ++
  sourceMode ++ [.kw .andKw, .kw .notTrue] ++ sourceMode) == none

end Core.DesignReadings
