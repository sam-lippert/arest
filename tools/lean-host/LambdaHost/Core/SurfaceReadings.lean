import LambdaHost.Core.Surface
import LambdaHost.Core.Vocabulary

/-!
An English statement of a view law uses FORML's own rule, conjunction and
biconditional. Its atoms have interpretations over *arbitrary* designs,
populations, callers and controls. Parsing must recover the same head and
ordered premises before any proposition is evaluated. A table pairing
theorem names with paraphrases would not establish that property.

The vocabulary here describes the mathematical projection. These are
statements about the app, not extra permissions or facts to assert in it.
-/
namespace Core.Surface.English
open Verbalization (Words BReading Tok plainReading bin vocabulary parse verbalize)

inductive Predicate where
  | sees | canRead | permitted | initial | root | lists | held | typed | selected | after
  | commits | validates | following | readableAfter | permittedAfter
  | layout | diagram | regions | ordered | sized | separated
  | visibleInRequest | row | offered | linked | readableInRequest | admissibleInRequest
deriving DecidableEq, Repr

def nouns := vocabulary [["Caller"], ["Control"], ["Object", "Type"], ["Object", "Type", "Instance"],
  ["Write"], ["Candidate", "Population"], ["View"], ["Design"], ["Population"], ["Request"]]

/-- Use the theorem's own four arguments when the reading stands alone.
The caller and the requested instance are projections of the same request. -/
def forRequest (verb : Words) :=
  plainReading ["Control"] [(verb, ["Request"]), (["under"], ["Design"]), (["over"], ["Population"])] []

def phrase : Predicate → BReading
  | .sees => plainReading ["Caller"] [(["sees"], ["Control"]), (["for"], ["Object","Type","Instance"])] []
  | .canRead => plainReading ["Caller"] [] ["may", "read"]
  | .permitted => plainReading ["Control"] [(["is","admissible","for"], ["Caller"]),
      (["at"], ["Object","Type","Instance"])] []
  | .initial => bin ["Caller"] ["starts","with"] ["Object","Type"]
  | .root => plainReading ["Object","Type"] [] ["has","rank","zero"]
  | .lists => plainReading ["Caller"] [(["sees"], ["Object","Type","Instance"]),
      (["in"], ["Object","Type"])] []
  | .held => plainReading ["Object","Type","Instance"] [] ["is","in","the","population"]
  | .typed => Join.instOfReading
  | .selected => bin ["Caller"] ["has","selected","the","requested"] ["Object","Type","Instance"]
  | .after => plainReading ["Caller"] [(["sees"], ["Control"]), (["for"], ["Object","Type","Instance"])]
      ["after","reflow"]
  | .commits => plainReading ["Write"] [] ["commits"]
  | .validates => bin ["Candidate","Population"] ["satisfies","the","constraints","for"] ["Write"]
  | .following => plainReading ["Caller"] [(["sees"], ["Control"]), (["for"], ["Object","Type","Instance"]),
      (["after"], ["Write"])] []
  | .readableAfter => bin ["Caller"] ["may","read","after"] ["Write"]
  | .permittedAfter => plainReading ["Control"] [(["is","admissible","for"], ["Caller"]),
      (["at"], ["Object","Type","Instance"]), (["after"], ["Write"])] []
  | .layout => plainReading ["View"] [] ["has","a","conforming","layout"]
  | .diagram => plainReading ["View"] [] ["has","a","valid","schema","diagram"]
  | .regions => plainReading ["View"] [] ["presents","resources","before","instances","before","detail","before","actions"]
  | .ordered => plainReading ["View"] [] ["retains","the","offered","controls","in","order"]
  | .sized => plainReading ["View"] [] ["keeps","rows","within","bounds","at","their","required","sizes"]
  | .separated => plainReading ["View"] [] ["maintains","the","required","gap","between","successive","rows"]
  | .visibleInRequest => forRequest ["is","visible","in","the","view","generated","for"]
  | .row => forRequest ["occurs","in","a","row","of","the","view","generated","for"]
  | .offered => forRequest ["is","offered","in","response","to"]
  | .linked => forRequest ["is","among","the","links","for"]
  | .readableInRequest => bin ["Request"] ["names","a","caller","who","may","read"] ["Population"]
  | .admissibleInRequest => forRequest ["is","admissible","for","the","caller","at","the","instance","specified","by"]

def recognize (r : BReading) : Option Predicate :=
  [Predicate.sees, .canRead, .permitted, .initial, .root, .lists, .held, .typed, .selected,
    .after, .commits, .validates, .following, .readableAfter, .permittedAfter, .layout, .diagram,
    .regions, .ordered, .sized, .separated, .visibleInRequest, .row, .offered, .linked,
    .readableInRequest, .admissibleInRequest].find? (fun p => phrase p == r)

/-- The head holds if and only if all its premises hold in the same binding. -/
structure Law where
  head : Predicate
  first : Predicate
  rest : List Predicate
deriving DecidableEq, Repr

def reading (l : Law) : Verbalization.Obj :=
  .rule true (phrase l.head) ((l.first :: l.rest).map fun p => (false, phrase p))

/-- A negative premise, an unknown reading or a one-way rule cannot
silently become a different law. -/
def compile : Verbalization.Obj → Option Law
  | .rule true head ((false, first) :: rest) => do
    let h ← recognize head
    let f ← recognize first
    let ps ← rest.mapM fun (neg,r) => if neg then none else recognize r
    return ⟨h, f, ps⟩
  | _ => none

def say (l : Law) := verbalize (reading l)
def read (ts : List Tok) := (parse nouns ts).bind compile

private theorem recognized (p : Predicate) : recognize (phrase p) = some p := by
  cases p <;> decide

private theorem wellFormed (p : Predicate) : Verbalization.wfB nouns (phrase p) = true := by
  cases p <;> decide

theorem recover (l : Law) : read (say l) = some l := by
  have hw : Verbalization.wf nouns (reading l) = true := by
    simp [reading, Verbalization.wf, wellFormed]
  rw [read, say, Verbalization.parse_verbalize nouns _ hw]
  have tail : (l.rest.map (fun p => (false, phrase p))).mapM
      (fun (neg,r) => if neg then none else recognize r) = some l.rest := by
    rw [List.mapM_map]
    simpa [Function.comp_def] using mapM_some (recognize ∘ phrase) id l.rest (fun p _ => recognized p)
  simp only [Option.bind_some, reading, List.map_cons, compile, recognized, tail]
  rfl

/-- An assignment to the nouns, and the independent measurement result
and pane mode of a second presentation of the same resource. -/
structure Context where
  design : Design
  population : List Fact
  input : List Fact
  request : Request
  control : Admissibility.Control
  typeName : Words
  nextProfile : Layout.Profile
  nextWidth : Nat
  nextMeasure : Admissibility.Control → Nat
  nextMode : Mode

/-- Keep the observed view free. A faulty view must be distinguishable from
the one generated by present, even when they offer the same set of controls. -/
def holds (x : Context) (v : View) : Predicate → Prop
  | .sees => shown v x.control
  | .canRead | .readableInRequest => mayRead x.request.caller x.population = true
  | .permitted | .admissibleInRequest => admissible x.design x.population x.request x.control
  | .initial => x.typeName ∈ v.roots
  | .root => ∃ s, (x.typeName, 0, s) ∈ SchemaView.ranking x.design
  | .lists => x.request.entity ∈ v.entries x.typeName
  | .held => x.request.entity ∈ (appPop x.request.machine x.population).holds
  | .typed => nounName x.typeName ∈ typesIn x.request.machine.instOf x.population x.request.entity
  | .selected => v.selected = some x.request.entity
  | .after =>
    let next := { x.request with
      profile := x.nextProfile
      width := x.nextWidth
      measure := x.nextMeasure
      mode := x.nextMode }
    shown (present x.design x.population next) x.control
  | .commits => (step x.design x.population x.input).2 = true
  | .validates => validSpec (schemaOf x.design) (candidate x.design x.population x.input) = true
  | .following => shown (display x.design x.population x.input x.request) x.control
  | .readableAfter => mayRead x.request.caller (step x.design x.population x.input).1 = true
  | .permittedAfter => admissible x.design (step x.design x.population x.input).1 x.request x.control
  | .layout =>
    SchemaView.Valid x.design ∧ v.context.flatten = [.resources, .instances, .detail, .actions] ∧
      v.rows.map Layout.Placed.item = offers x.design x.population x.request ∧
      Layout.Fits x.request.profile x.request.width 0
        (Layout.extent x.request.profile x.request.measure (offers x.design x.population x.request))
        x.request.measure v.rows
  | .diagram => SchemaView.Valid x.design
  | .regions => v.context.flatten = [.resources, .instances, .detail, .actions]
  | .ordered => v.rows.map Layout.Placed.item = offers x.design x.population x.request
  | .sized =>
    let p := x.request.profile
    let stop := Layout.extent p x.request.measure (offers x.design x.population x.request)
    ∀ r ∈ v.rows, p.inset ≤ r.x ∧ r.x + r.width + p.inset ≤ x.request.width + 2 * p.inset ∧
      0 ≤ r.y ∧ r.y + r.height ≤ stop ∧ p.hit ≤ r.width ∧ p.hit ≤ r.height ∧
      p.density ≤ r.height ∧ x.request.measure r.item ≤ r.height
  | .separated => v.rows.Pairwise fun a b => a.y + a.height + x.request.profile.gap ≤ b.y
  | .visibleInRequest => shown (present x.design x.population x.request) x.control
  | .row => x.control ∈ (present x.design x.population x.request).rows.map Layout.Placed.item
  | .offered => x.control ∈ offers x.design x.population x.request
  | .linked =>
    let q := x.request
    x.control ∈ Admissibility.allLinks (schema q x.population) (appPop q.machine x.population)
      (relsOf x.design) (typesIn q.machine.instOf x.population) readOp q.caller q.entity

/-- The list rule uses the instance-of reading from instances.md. Its
ordered roles are the requested instance and the name of the object type.
Only a complete pair in the machine's membership relation witnesses it. -/
theorem typedMembership (x : Context) (v : View) :
    holds x v .typed ↔
      (x.request.machine.instOf, [x.request.entity, nounName x.typeName]) ∈ x.population := by
  rw [holds, typesIn, List.mem_filterMap]
  constructor
  · rintro ⟨row, hrow, h⟩
    match row with
    | [e,t] =>
      by_cases he : e = x.request.entity
      · simp [he] at h
        exact mem_ofType.mp (by simpa [he, h] using hrow)
      · simp [he] at h
    | [] | [_] | _ :: _ :: _ :: _ => contradiction
  · exact fun h => ⟨_, mem_ofType.mpr h, by simp⟩

def all (x : Context) (v : View) : List Predicate → Prop
  | [] => True
  | p :: ps => holds x v p ∧ all x v ps

def premises (x : Context) (v : View) (l : Law) : Prop :=
  holds x v l.first ∧ all x v l.rest

def meansAt (x : Context) (v : View) (l : Law) : Prop :=
  holds x v l.head ↔ premises x v l

def means (x : Context) := meansAt x (present x.design x.population x.request)

def contract : List Law :=
  [⟨.initial, .canRead, [.root]⟩, ⟨.lists, .canRead, [.held, .typed]⟩,
   ⟨.selected, .canRead, [.held]⟩, ⟨.sees, .canRead, [.permitted]⟩,
   ⟨.layout, .diagram, [.regions, .ordered, .sized, .separated]⟩]

def laws : List Law := contract ++
  [⟨.after, .sees, []⟩, ⟨.commits, .validates, []⟩, ⟨.following, .readableAfter, [.permittedAfter]⟩]

/-- Read a whole specification. One unknown sentence rejects it. -/
def readAll (sentences : List (List Tok)) := sentences.mapM read

theorem recoverAll (ls : List Law) : readAll (ls.map say) = some ls := by
  rw [readAll, List.mapM_map]
  simpa [Function.comp_def] using mapM_some (read ∘ say) id ls (fun l _ => recover l)

/-- The four observational rules quantify the roles they mention. In the
list rule the instance ranges over *all* entries, independently of selection.
The layout is required, so evaluate the body of its decoded definition. -/
def check (x : Context) (v : View) (l : Law) : Prop :=
  match l.head with
  | .initial => ∀ t, meansAt { x with typeName := t } v l
  | .lists => ∀ t e, meansAt { x with typeName := t, request.entity := e } v l
  | .sees => ∀ k, meansAt { x with control := k } v l
  | .layout => premises x v l
  | _ => meansAt x v l

def accepts (x : Context) (v : View) (sentences : List (List Tok)) : Prop :=
  ∃ ls, readAll sentences = some ls ∧ ls = contract ∧ ∀ l ∈ ls, check x v l

/-- Both directions, for arbitrary views. In particular, a missing action
region or an out-of-bounds row cannot pass just because visibility agrees. -/
theorem characterizes (x : Context) (v : View) :
    accepts x v (contract.map say) ↔
      SchemaView.Valid x.design ∧ presentable x.design x.population x.request v := by
  simp only [accepts, recoverAll, Option.some.injEq, exists_eq_left', true_and]
  simp only [contract, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  simp only [check, meansAt, premises, all, holds, and_true, presentable, Layout.Fits]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨e,a,b,c,f,d,g,h⟩, fun ⟨e,a,b,c,f,d,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

theorem sound (x : Context) (l : Law) (h : l ∈ laws) : means x l := by
  simp only [laws, contract, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [means, meansAt, premises, all, holds, and_true, present]
    cases mayRead x.request.caller x.population <;> simp [(SchemaView.correct x.design).initial]
  · simp only [means, meansAt, premises, all, holds, and_true, present, instances]
    cases mayRead x.request.caller x.population <;> simp
  · simp [means, meansAt, premises, all, holds, present]
  · simp only [means, meansAt, premises, all, holds, and_true]
    exact visible ..
  · simp only [means, meansAt, premises, all, holds, and_true, Layout.Fits]
  · simp only [means, meansAt, premises, all, holds, and_true]
    exact ((adapt x.design x.population x.request x.nextProfile x.nextWidth
      x.nextMeasure x.nextMode).2.2 x.control).symm
  · simp only [means, meansAt, premises, all, holds, step, and_true]
    split <;> simp_all
  · simp only [means, meansAt, premises, all, holds, display, and_true]
    exact visible ..

/-- A truncated document cannot certify any view, including an empty one. -/
theorem incomplete (x : Context) (v : View) (ls : List Law) (short : ls.length < contract.length) :
    ¬accepts x v (ls.map say) := by
  rintro ⟨parsed, eq, same, _⟩
  rw [recoverAll, same, Option.some.injEq] at eq
  exact Nat.ne_of_lt short (congrArg List.length eq)

example (x : Context) (v : View) : ¬accepts x v ((contract.take 4).map say) :=
  incomplete x v _ (by decide)

structure Correct : Prop where
  membership : phrase .typed = Join.instOfReading ∧ ∀ x v, holds x v .typed ↔
    (x.request.machine.instOf, [x.request.entity, nounName x.typeName]) ∈ x.population
  roundTrip : Verbalization.RoundTrip read id say
  exactLaw : ∀ l, read (say l) = some l
  whole : Verbalization.RoundTrip readAll id (List.map say)
  characterizes : ∀ x v, accepts x v (contract.map say) ↔
    SchemaView.Valid x.design ∧ presentable x.design x.population x.request v
  failsClosed : ∀ x v (ls : List Law), ls.length < contract.length → ¬accepts x v (ls.map say)
  interpreted : ∀ x, ∀ l ∈ laws, ∃ decoded, read (say l) = some decoded ∧ decoded = l ∧ means x decoded

theorem correct : Correct :=
  ⟨⟨rfl, typedMembership⟩, fun _ l _ => by simp [recover], recover, fun _ ls _ => by simp [recoverAll], characterizes, incomplete,
    fun x l h => ⟨l, recover l, rfl, sound x l h⟩⟩

end Core.Surface.English
