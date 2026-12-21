import LambdaHost.Core.AtomReadings
import LambdaHost.Core.GuardImpact
import LambdaHost.Core.Readings
import LambdaHost.SemanticRoundTrip

/-!
The two asserted relations in the Guard section of metamodel/state.md.
The source interpretation resolves a primary reading in the surrounding
design. The target uses the two keys and the role order consumed by groups.
Testing equality at every population detects a missing key, a wrong key or
a swapped argument even when the live population is empty.
-/
namespace Core.Serve.Guard.Meaning
open Verbalization (BReading Tok)

def guardsTransition : BReading := Verbalization.bin ["Guard"] ["guards"] ["Transition"]
def referencesFactType : BReading := Verbalization.bin ["Guard"] ["references"] ["Fact", "Type"]

def bindings : List (BReading × String) :=
  [(guardsTransition, attaches), (referencesFactType, references)]

def Bound (ds : List Verbalization.Obj) : Prop :=
  ∀ pair ∈ bindings, ftKey ds pair.1 = some pair.2

def vocabulary := Verbalization.vocabulary [["Guard"], ["Transition"], ["Fact", "Type"]]

def declarations : List (List Tok) :=
  [[.word "Guard", .word "references", .word "Fact", .word "Type"],
   [.word "Guard", .word "guards", .word "Transition"]]

def design : List Verbalization.Obj :=
  [.factType referencesFactType false, .factType guardsTransition false]

/- Check the names produced by the ordinary primary-reading compiler.
The legacy split in capWord recurses using a well-founded measure. -/
set_option maxHeartbeats 2000000 in
private theorem names : nameOf [] guardsTransition = attaches ∧ nameOf [] referencesFactType = references := by
  have parts : "Guard".splitOn "-" = ["Guard"] ∧ "guards".splitOn "-" = ["guards"] ∧
      "Transition".splitOn "-" = ["Transition"] ∧ "references".splitOn "-" = ["references"] ∧
      "Fact".splitOn "-" = ["Fact"] ∧ "Type".splitOn "-" = ["Type"] := by
    repeat' apply And.intro
    all_goals
      simp only [String.splitOn]
      repeat' first
        | rw [ite_eq_right (by decide +kernel)]
        | rw [ite_eq_left (by decide +kernel)]
        | rw [String.splitOnAux.eq_def]
      decide +kernel
  change String.join (["Guard", "guards", "Transition"].map capWord) = attaches ∧
    String.join (["Guard", "references", "Fact", "Type"].map capWord) = references
  simp only [List.map_cons, List.map_nil, capWord, parts]
  decide +kernel

theorem declared : declarations.mapM (Verbalization.parse vocabulary) = some design ∧ Bound design := by
  constructor
  · decide
  · intro pair hp
    simp [bindings] at hp
    rcases hp with rfl | rfl
    · change some (ftName [] [referencesFactType, guardsTransition] guardsTransition 1) = some attaches
      simp only [ftName, pascalOK, List.all_cons, names.1, names.2]
      decide +kernel
    · change some (ftName [] [referencesFactType, guardsTransition] referencesFactType 0) = some references
      simp only [ftName, pascalOK, List.all_cons, names.1, names.2]
      decide +kernel

inductive Relation where
  | guards | refers
deriving DecidableEq

def phrase : Relation → BReading
  | .guards => guardsTransition
  | .refers => referencesFactType

def key : Relation → String
  | .guards => attaches
  | .refers => references

/-- Literal slots in the source keep the guard and the second player distinct. -/
def sentence (r : Relation) (g y : String) : List Tok :=
  match r with
  | .guards => [.word "Guard", .lit g, .word "guards", .word "Transition", .lit y]
  | .refers => [.word "Guard", .lit g, .word "references", .word "Fact", .word "Type", .lit y]

abbrev Instance := Relation × String × String

def admitted (s : List Tok) : Prop := ∃ r g y, sentence r g y = s

def say (i : Instance) :=
  Verbalization.verbalize (.fact (phrase i.1) [i.2.1, i.2.2])

def read (s : List Tok) : Option Instance := do
  let (r, [g, y]) ← AtomReadings.read vocabulary s | none
  if r == guardsTransition then return (.guards, g, y)
  if r == referencesFactType then return (.refers, g, y)
  none

/-- A positive instance denotes membership in the declared primary relation.
Its key comes from the design, independent of the implementation's constants. -/
def source (ds : List Verbalization.Obj) (s : List Tok) (P : List Fact) : Prop :=
  ∃ row, AtomReadings.read vocabulary s = some row ∧
    ∃ k, ftKey ds row.1 = some k ∧ (k, row.2) ∈ P

def target (i : Instance) (P : List Fact) : Prop := (key i.1, [i.2.1, i.2.2]) ∈ P

theorem words (r : Relation) (g y : String) : say (r, g, y) = sentence r g y := by
  cases r <;> rfl

theorem parsed (r : Relation) (g y : String) :
    AtomReadings.read vocabulary (sentence r g y) = some (phrase r, [g, y]) := by
  have hw : Verbalization.wfB vocabulary (phrase r) = true := by cases r <;> decide
  rw [← words]
  apply (AtomReadings.read_iff ..).mpr
  apply Verbalization.parse_verbalize
  simp [Verbalization.wf, hw]
  cases r <;> rfl

theorem restored (r : Relation) (g y : String) : read (sentence r g y) = some (r,g,y) := by
  rw [read, parsed]
  cases r <;> rfl

theorem membership {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact)
    (r : Relation) (g y : String) :
    source ds (sentence r g y) P ↔ (key r, [g, y]) ∈ P := by
  have hk : ftKey ds (phrase r) = some (key r) :=
    bound (phrase r, key r) (by cases r <;> simp [bindings, phrase, key])
  simp [source, parsed, hk]

/-- Each direction has a separate failure mode. A reader can recover the
words but refer to the wrong relation. A singleton population detects it. -/
theorem correspondence (ds : List Verbalization.Obj) :
    Verbalization.SemanticRoundTrip read say admitted (fun _ => True) (source ds) target ↔
      Bound ds := by
  constructor
  · intro rt
    have resolved (r : Relation) : ftKey ds (phrase r) = some (key r) := by
      have same := rt.preserves ⟨r, "g", "y", rfl⟩ (restored r "g" "y")
      have seen : source ds (sentence r "g" "y") [(key r, ["g", "y"])] := by
        rw [same]
        exact List.mem_singleton_self _
      simpa [source, parsed] using seen
    intro pair hp
    simp [bindings] at hp
    rcases hp with rfl | rfl
    · exact resolved .guards
    · exact resolved .refers
  · intro bound
    constructor
    · rintro _ ⟨r, g, y, rfl⟩
      exact ⟨(r, g, y), restored r g y, trivial, funext fun P => propext (membership bound P r g y)⟩
    · rintro ⟨r, g, y⟩ _
      rw [words]
      exact ⟨⟨r, g, y, rfl⟩, restored r g y⟩

/- Keep the identity of the guard through the two projections. Several
guards can name the same set of keys and one can have no references. -/
def attached (P : List Fact) (tr : String) : List String :=
  (ofType P attaches).flatMap fun
    | [g,t] => if t == tr then [g] else []
    | _ => []

def keys (P : List Fact) (g : String) : List String :=
  (ofType P references).flatMap fun
    | [a,k] => if a == g then [k] else []
    | _ => []

def namedGroups (P : List Fact) (tr : String) : List (String × List String) :=
  (attached P tr).map fun g => (g, keys P g)

theorem project (P : List Fact) (tr : String) :
    (namedGroups P tr).map Prod.snd = groups P tr := by
  rw [namedGroups, List.map_map]
  rfl

private theorem mem_attached (P : List Fact) (g tr : String) :
    g ∈ attached P tr ↔ (attaches, [g, tr]) ∈ P := by
  rw [attached, List.mem_flatMap, ← mem_ofType]
  constructor
  · rintro ⟨r, hr, hg⟩
    split at hg
    · simp [List.mem_ite_nil_right] at hg
      obtain ⟨rfl,rfl⟩ := hg
      exact hr
    · contradiction
  · intro h
    exact ⟨_, h, by simp⟩

private theorem mem_keys (P : List Fact) (g k : String) :
    k ∈ keys P g ↔ (references, [g, k]) ∈ P := by
  rw [keys, List.mem_flatMap, ← mem_ofType]
  constructor
  · rintro ⟨r, hr, hk⟩
    split at hk
    · simp [List.mem_ite_nil_right] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact hr
    · contradiction
  · intro h
    exact ⟨_, h, by simp⟩

theorem group {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact) (tr g : String)
    (ks : List String) :
    (g, ks) ∈ namedGroups P tr ↔ source ds (sentence .guards g tr) P ∧ ks = keys P g := by
  simp [namedGroups, mem_attached, membership bound, key]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, h, rfl, rfl⟩

theorem referenced {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact) (g k : String) :
    k ∈ keys P g ↔ source ds (sentence .refers g k) P := by
  rw [membership bound]
  exact mem_keys P g k

theorem noGuard {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact) (tr : String) :
    groups P tr = [] ↔ ¬∃ g, source ds (sentence .guards g tr) P := by
  rw [← project]
  simp [namedGroups, List.eq_nil_iff_forall_not_mem, mem_attached, membership bound, key]

theorem emptyGuard {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact) (tr : String) :
    [] ∈ groups P tr ↔ ∃ g, source ds (sentence .guards g tr) P ∧
      ¬∃ k, source ds (sentence .refers g k) P := by
  rw [← project]
  simp [namedGroups, List.eq_nil_iff_forall_not_mem, mem_attached, mem_keys, membership bound, key]

/-- The positive event supports its own type. The same event must witness
every other reference through a player in the first role of a stored fact. -/
def allows (ds : List Verbalization.Obj) (P : List Fact) (tr : String) (event : Fact) : Prop :=
  ∀ g, source ds (sentence .guards g tr) P →
    (∃ k, source ds (sentence .refers g k) P) ∧
    ∀ k, source ds (sentence .refers g k) P →
      k = event.1 ∨ ∃ x ∈ event.2, ∃ w ∈ P, w.1 = k ∧ w.2.head? = some x

theorem passage {ds : List Verbalization.Obj} (bound : Bound ds) (P : List Fact) (tr : String) (e : Fact) :
    permits P tr e = true ↔ allows ds P tr e := by
  simp only [allows, membership bound, key, permits_iff, Supported, Witness]

structure Correct : Prop where
  declarationsRead : declarations.mapM (Verbalization.parse vocabulary) = some design ∧ Bound design
  exact : ∀ ds, Verbalization.SemanticRoundTrip read say admitted (fun _ => True) (source ds) target ↔ Bound ds
  projection : ∀ P tr, (namedGroups P tr).map Prod.snd = groups P tr
  attachment : ∀ {ds}, Bound ds → ∀ P tr g ks,
    (g, ks) ∈ namedGroups P tr ↔ source ds (sentence .guards g tr) P ∧ ks = keys P g
  reference : ∀ {ds}, Bound ds → ∀ P g k, k ∈ keys P g ↔ source ds (sentence .refers g k) P
  absent : ∀ {ds}, Bound ds → ∀ P tr, groups P tr = [] ↔ ¬∃ g, source ds (sentence .guards g tr) P
  empty : ∀ {ds}, Bound ds → ∀ P tr, [] ∈ groups P tr ↔
    ∃ g, source ds (sentence .guards g tr) P ∧ ¬∃ k, source ds (sentence .refers g k) P
  decision : ∀ {ds}, Bound ds → ∀ P tr e, permits P tr e = true ↔ allows ds P tr e

theorem correct : Correct :=
  ⟨declared, correspondence, project, group, referenced, noGuard, emptyGuard, passage⟩

end Core.Serve.Guard.Meaning
