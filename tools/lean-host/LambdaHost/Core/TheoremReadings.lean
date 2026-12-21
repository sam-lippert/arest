import LambdaHost.Core.AtomReadings

/-!
A theorem is a population of facts about its statement and proof. The
two roots share an expression vocabulary. In an application the function
and the operand have separate roles even when both are the same term.
A reference's distance counts outwards from zero. The order of rows
carries no information about which variable a reference denotes.
-/
namespace Core.TheoremReadings
open Verbalization (Tok BReading plainReading verbalize)

inductive Form where
  | theoremBody | constant | sort | natural | string | bound | free | mvar | application
  | forallE | lambda | letE | projection | annotation | conjunction | disjunction
  | equivalence | negation | equality | inequality | existential
deriving DecidableEq, Repr, Inhabited

def forms : List Form :=
  [.theoremBody, .constant, .sort, .natural, .string, .bound, .free, .mvar, .application, .forallE,
   .lambda, .letE, .projection, .annotation, .conjunction, .disjunction, .equivalence, .negation,
   .equality, .inequality, .existential]

def nouns : List Verbalization.Words :=
  [["Theorem"], ["Expression"], ["Name","List"], ["Constant"], ["Universe","List"], ["Numeral"], ["Text","Value"], ["Binder","Distance"], ["Identifier"], ["Parameter"], ["Binder","Style"], ["Truth","Value"], ["Field","Index"], ["Structure","Name"], ["Metadata"]]

def vocabulary := Verbalization.vocabulary nouns

def phrase : Form → BReading
  | .theoremBody => plainReading ["Theorem"]
      [(["has","statement"], ["Expression"]), (["and","proof"], ["Expression"]), (["with","universe","parameters"], ["Name","List"]), (["in","mutual","group"], ["Name","List"])] []
  | .constant => plainReading ["Expression"]
      [(["names"], ["Constant"]), (["at"], ["Universe","List"])] []
  | .sort => plainReading ["Expression"]
      [(["is","a","sort","at"], ["Universe","List"])] []
  | .natural => plainReading ["Expression"]
      [(["is","the","natural","number"], ["Numeral"])] []
  | .string => plainReading ["Expression"]
      [(["is","the","text"], ["Text","Value"])] []
  | .bound => plainReading ["Expression"]
      [(["refers","outward","by"], ["Binder","Distance"])] []
  | .free => plainReading ["Expression"]
      [(["refers","to","free","variable"], ["Identifier"])] []
  | .mvar => plainReading ["Expression"]
      [(["refers","to","metavariable"], ["Identifier"])] []
  | .application => plainReading ["Expression"]
      [(["applies"], ["Expression"]), (["to"], ["Expression"])] []
  | .forallE => plainReading ["Expression"]
      [(["universally","binds"], ["Parameter"]), (["of","type"], ["Expression"]), (["in"], ["Expression"]), (["with"], ["Binder","Style"])] []
  | .lambda => plainReading ["Expression"]
      [(["abstracts"], ["Parameter"]), (["of","type"], ["Expression"]), (["from"], ["Expression"]), (["with"], ["Binder","Style"])] []
  | .letE => plainReading ["Expression"]
      [(["defines"], ["Parameter"]), (["of","type"], ["Expression"]), (["as"], ["Expression"]), (["in"], ["Expression"]), (["with","independence","flag"], ["Truth","Value"])] []
  | .projection => plainReading ["Expression"]
      [(["projects","field"], ["Field","Index"]), (["of"], ["Structure","Name"]), (["from"], ["Expression"])] []
  | .annotation => plainReading ["Expression"]
      [(["annotates"], ["Expression"]), (["with"], ["Metadata"])] []
  | .conjunction => plainReading ["Expression"]
      [(["is","the","conjunction","of"], ["Expression"]), (["and"], ["Expression"])] []
  | .disjunction => plainReading ["Expression"]
      [(["is","the","disjunction","of"], ["Expression"]), (["and"], ["Expression"])] []
  | .equivalence => plainReading ["Expression"]
      [(["asserts","equivalence","of"], ["Expression"]), (["and"], ["Expression"])] []
  | .negation => plainReading ["Expression"]
      [(["negates"], ["Expression"])] []
  | .equality => plainReading ["Expression"]
      [(["equates"], ["Expression"]), (["with"], ["Expression"]), (["in","type"], ["Expression"]), (["at"], ["Universe","List"])] []
  | .inequality => plainReading ["Expression"]
      [(["distinguishes"], ["Expression"]), (["from"], ["Expression"]), (["in","type"], ["Expression"]), (["at"], ["Universe","List"])] []
  | .existential => plainReading ["Expression"]
      [(["asserts","existence","in","type"], ["Expression"]), (["satisfying"], ["Expression"]), (["at"], ["Universe","List"])] []

def identify (r : BReading) : Option Form := forms.find? (fun f => phrase f == r)

structure Entry where
  form : Form
  key : String
  fields : List String
deriving DecidableEq, Repr, Inhabited

def Entry.row (e : Entry) : AtomReadings.Row := (phrase e.form, e.key :: e.fields)
def Entry.valid (e : Entry) := e.fields.length = (phrase e.form).mids.length

def entry? (r : AtomReadings.Row) : Option Entry := do
  let f ← identify r.1
  let k :: vs := r.2 | none
  return ⟨f,k,vs⟩

def say (e : Entry) := verbalize (AtomReadings.object e.row)
def read (ts : List Tok) := (AtomReadings.read vocabulary ts).bind entry?

set_option maxHeartbeats 2500000 in
theorem known (f : Form) :
    identify (phrase f) = some f ∧ Verbalization.wfB vocabulary (phrase f) = true := by
  cases f <;> decide

theorem one (e : Entry) (h : e.valid) : read (say e) = some e := by
  unfold Entry.valid at h
  have hw : Verbalization.wf vocabulary (AtomReadings.object e.row) = true := by
    simp [Verbalization.wf, AtomReadings.object, Entry.row, (known e.form).2, h]
  have parsed := (AtomReadings.read_iff vocabulary (say e) e.row).mpr
    (Verbalization.parse_verbalize vocabulary _ hw)
  rw [read, parsed, Option.bind_some]
  simp [entry?, Entry.row, (known e.form).1]

def readAll (lines : List (List Tok)) := lines.mapM read

theorem recover (es : List Entry) (h : ∀ e ∈ es, e.valid) :
    readAll (es.map say) = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hd, ht⟩ := List.forall_mem_cons.mp h
    unfold readAll at *
    rw [List.map_cons, List.mapM_cons, one e hd, ih ht]
    rfl

/-- Require one row per identity. A duplicate and a missing row both fail.
Theorem names and expression numbers live in different populations. -/
def lookup (es : List Entry) (root : Bool) (k : String) : Option Entry :=
  match es.filter (fun e => (e.form == .theoremBody) == root && e.key == k) with
  | [e] => some e
  | _ => none

theorem reorder {es fs : List Entry} (p : es.Perm fs) : lookup es = lookup fs := by
  funext root k
  let q := fun e : Entry => (e.form == .theoremBody) == root && e.key == k
  have h := p.filter q
  unfold lookup
  generalize es.filter q = as, fs.filter q = bs at *
  cases as with
  | nil => cases h.symm.eq_nil; rfl
  | cons a as =>
    cases as with
    | nil => cases List.perm_singleton.mp h.symm; rfl
    | cons b bs' =>
      have len := h.length_eq
      cases bs with
      | nil => simp at len
      | cons c cs => cases cs <;> first | rfl | simp at len

def Correct : Prop :=
  AtomReadings.Correct ∧
  ∀ es : List Entry, (∀ e ∈ es, e.valid) → ∀ fs, es.Perm fs →
    readAll (fs.map say) = some fs ∧ (readAll (fs.map say)).map lookup = some (lookup es)

theorem correct : Correct := by
  refine ⟨AtomReadings.correct, ?_⟩
  intro es h fs p
  have eq := recover fs fun e he => h e (p.mem_iff.mpr he)
  exact ⟨eq, by rw [eq, Option.map_some, reorder p]⟩

end Core.TheoremReadings
