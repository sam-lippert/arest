/-
WHAT A SCHEMA CHANGE ASKS OF STORAGE, CALCULATED. Codd's relations at the grain the relational map holds them: storage
is a list of relations, each named and with its places, and a map is the relations a schema asks storage for. A change
of schema is installed by what takes storage from the old map to the new (ops): a relation the old map lacks is created
with its places; a place an existing relation lacks is added. Nothing is dropped or renamed, so an extension that keeps
each relation of the old map, with its places, is installed exactly, and a removal or a reinterpretation asks for a
migration not stated here. Core.Storage reads the app's map off the relational map's cells.

Proved of any two maps, over names and places of any types with decidable equality:
  ops_apply: over storage holding the old map's entries of the new map's relations, each named once, the operations
    leave each relation of the new map holding exactly its places and those the old map's held, and every other
    relation as it was.
  ops_exact: so where the new map keeps each relation of the old, with its places, the operations take storage holding
    the old map to storage holding exactly the new.
  relOps_local, ops_local: what a relation asks depends only on the old map's entry of its name; relOps_held: one the
    old map holds with every place it has asks nothing.
  ops_cost: the operations' cost at a host's cost for each, a relation created or a place added, is what each
    relation of the new map costs (relCost).

And by Lean evaluating the definitions over a scenario, of a map at the grain of fact types and the roles their
uniqueness spans: a fact type whose uniqueness spans one role is absorbed into the relation of that role's player (each
of those entities has at most one fact of it), as a place of that relation; one whose uniqueness spans every role is a
relation of its own, of its arity; an entity type identified by an id is a relation keyed by it. The scenario: entity
type A with one fact type, a second fact type of A, the same for B, then a many-to-many fact type between A and B whose
uniqueness spans both roles.
  scenario_ops: five operations: A's relation created with its id and first place, a place added, the same for B, and
    the many-to-many fact type's own relation of two places.
  b_independent: declaring B asks the same of storage whether or not A was declared first.
  scenario_registered: so the change costs three relation creations (two of two places, one of two places) and two
    place additions, at a host's cost for each, and the declaration rows the reader writes.
  runtime_eq: a host's runtime for the scenario is its time per application times the applications, plus each of
    those operations at its cost on that host.
-/
namespace RmapCost

/-! ### What a change asks of storage -/

/-- What storage is asked. -/
inductive Op (κ γ : Type) where
  | createRelation (name : κ) (places : List γ)
  | addPlace (name : κ) (place : γ)
deriving DecidableEq, Repr

/-- A host's cost for each operation: creating a relation of n places, adding a place. -/
def opCost {κ γ : Type} (cCreate : Nat → Nat) (cPlace : Nat) : Op κ γ → Nat
  | .createRelation _ places => cCreate places.length
  | .addPlace _ _ => cPlace

section Storage
variable {κ γ : Type} [DecidableEq κ]

/-- The places of the first relation of a name. -/
def lookup : List (κ × List γ) → κ → Option (List γ)
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else lookup rest n

/-- What one relation of the new map asks, against the old map. -/
def relOps [DecidableEq γ] (old : List (κ × List γ)) (p : κ × List γ) : List (Op κ γ) :=
  match lookup old p.1 with
  | none => [Op.createRelation p.1 p.2]
  | some oc => (p.2.filter fun c => !oc.contains c).map (Op.addPlace p.1)

/-- What takes storage from one map to another. -/
def ops [DecidableEq γ] (old new : List (κ × List γ)) : List (Op κ γ) := new.flatMap (relOps old)

/-- Storage after a place is added: the place appended to the first relation of its name. -/
def addPlaceTo : List (κ × List γ) → κ → γ → List (κ × List γ)
  | [], _, _ => []
  | (k, v) :: rest, n, c => if k = n then (k, v ++ [c]) :: rest else (k, v) :: addPlaceTo rest n c

/-- Storage after an operation: a relation created is added with its places; a place, to its relation. -/
def applyOp (st : List (κ × List γ)) : Op κ γ → List (κ × List γ)
  | .createRelation n ps => st ++ [(n, ps)]
  | .addPlace n c => addPlaceTo st n c

theorem lookup_mem : ∀ {l : List (κ × List γ)} {n : κ} {v : List γ}, lookup l n = some v → (n, v) ∈ l
  | [], _, _, h => by simp [lookup] at h
  | (k, w) :: rest, n, v, h => by
    unfold lookup at h
    split at h
    · next hk => cases h; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_of_mem : ∀ {l : List (κ × List γ)}, (l.map (·.1)).Nodup → ∀ {n : κ} {v : List γ}, (n, v) ∈ l →
    lookup l n = some v
  | [], _, _, _, h => by simp at h
  | (k, w) :: rest, hn, n, v, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    unfold lookup
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hne : k ≠ n := fun hk => hn.1 ⟨(n, v), h, hk.symm ▸ rfl⟩
      simp only [hne, ite_false]
      exact lookup_of_mem hn.2 h

theorem lookup_isSome : ∀ {l : List (κ × List γ)} {n : κ}, (lookup l n).isSome = true ↔ n ∈ l.map (·.1)
  | [], _ => by simp [lookup]
  | (k, w) :: rest, n => by
    unfold lookup
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk, lookup_isSome, eq_comm]

theorem lookup_addPlaceTo (c : γ) : ∀ (st : List (κ × List γ)) (n m : κ),
    lookup (addPlaceTo st n c) m = if m = n then (lookup st m).map (· ++ [c]) else lookup st m
  | [], n, m => by by_cases h : m = n <;> simp [addPlaceTo, lookup, h]
  | (k, v) :: rest, n, m => by
    by_cases hk : k = n
    · subst hk
      by_cases hm : k = m
      · subst hm; simp [addPlaceTo, lookup]
      · simp [addPlaceTo, lookup, hm, Ne.symm hm]
    · have ih := lookup_addPlaceTo c rest n m
      by_cases hm : k = m
      · subst hm; simp [addPlaceTo, lookup, hk]
      · simp only [addPlaceTo, hk, ite_false, lookup, hm, ih]

theorem lookup_append_single (st : List (κ × List γ)) (n m : κ) (ps : List γ) :
    lookup (st ++ [(n, ps)]) m = match lookup st m with
      | some v => some v
      | none => if n = m then some ps else none := by
  induction st with
  | nil => simp [lookup]
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    by_cases hk : k = m
    · subst hk; simp [lookup]
    · simp [lookup, hk, ih]

/-- What one relation's operations do to storage holding what the old map holds of it: the relation then holds exactly
its places and those it held, and no other relation changes. -/
theorem relOps_apply [DecidableEq γ] {old st : List (κ × List γ)} {p : κ × List γ}
    (h : lookup st p.1 = lookup old p.1) :
    (∃ cs, lookup ((relOps old p).foldl applyOp st) p.1 = some cs ∧
      ∀ c, c ∈ cs ↔ c ∈ p.2 ∨ ∃ oc, lookup old p.1 = some oc ∧ c ∈ oc) ∧
    ∀ m, m ≠ p.1 → lookup ((relOps old p).foldl applyOp st) m = lookup st m := by
  unfold relOps
  cases ho : lookup old p.1 with
  | none =>
    rw [ho] at h
    refine ⟨⟨p.2, ?_, fun c => by simp⟩, fun m hm => ?_⟩
    · simp only [List.foldl, applyOp, lookup_append_single, h]; simp
    · simp only [List.foldl, applyOp, lookup_append_single]
      cases hs : lookup st m with
      | some v => rfl
      | none => simp [Ne.symm hm]
  | some oc =>
    rw [ho] at h
    have key : ∀ (cs : List γ) (st' : List (κ × List γ)) (v : List γ), lookup st' p.1 = some v →
        lookup ((cs.map (Op.addPlace p.1)).foldl applyOp st') p.1 = some (v ++ cs) ∧
          ∀ m, m ≠ p.1 → lookup ((cs.map (Op.addPlace p.1)).foldl applyOp st') m = lookup st' m := by
      intro cs
      induction cs with
      | nil => intro st' v hv; exact ⟨by simpa using hv, fun _ _ => rfl⟩
      | cons c cs ih =>
        intro st' v hv
        have h1 : lookup (applyOp st' (.addPlace p.1 c)) p.1 = some (v ++ [c]) := by
          simp [applyOp, lookup_addPlaceTo, hv]
        obtain ⟨ha, hb⟩ := ih (applyOp st' (.addPlace p.1 c)) (v ++ [c]) h1
        refine ⟨by simpa using ha, fun m hm => ?_⟩
        rw [List.map_cons, List.foldl_cons, hb m hm]
        simp [applyOp, lookup_addPlaceTo, hm]
    obtain ⟨ha, hb⟩ := key (p.2.filter fun c => !oc.contains c) st oc h
    refine ⟨⟨_, ha, fun c => ?_⟩, hb⟩
    have hcf : (oc.contains c = false) ↔ c ∉ oc := by simp
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', hcf]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inr ⟨oc, rfl, h⟩
      · exact Or.inl h
    · rintro (h | ⟨_, he, h⟩)
      · by_cases hin : c ∈ oc
        · exact Or.inl hin
        · exact Or.inr ⟨h, hin⟩
      · cases he; exact Or.inl h

/-- What the operations do to storage holding the old map's entries of the new map's relations, each named once: each
relation of the new map then holds exactly its places and those the old map's held, and every other relation is as it
was. -/
theorem ops_apply [DecidableEq γ] {old : List (κ × List γ)} : ∀ (new st : List (κ × List γ)),
    (new.map (·.1)).Nodup → (∀ p ∈ new, lookup st p.1 = lookup old p.1) →
    (∀ p ∈ new, ∃ cs, lookup ((ops old new).foldl applyOp st) p.1 = some cs ∧
      ∀ c, c ∈ cs ↔ c ∈ p.2 ∨ ∃ oc, lookup old p.1 = some oc ∧ c ∈ oc) ∧
    ∀ m, m ∉ new.map (·.1) → lookup ((ops old new).foldl applyOp st) m = lookup st m
  | [], st, _, _ => ⟨fun _ h => by simp at h, fun _ _ => rfl⟩
  | p :: rest, st, hn, hst => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨⟨cs, hcs, hc⟩, hframe⟩ := relOps_apply (hst p List.mem_cons_self)
    have hst1 : ∀ q ∈ rest, lookup ((relOps old p).foldl applyOp st) q.1 = lookup old q.1 := by
      intro q hq
      have hne : q.1 ≠ p.1 := fun he => hn.1 (List.mem_map.mpr ⟨q, hq, he⟩)
      rw [hframe q.1 hne, hst q (List.mem_cons_of_mem _ hq)]
    obtain ⟨ih1, ih2⟩ := ops_apply rest _ hn.2 hst1
    have hops : ops old (p :: rest) = relOps old p ++ ops old rest := by simp [ops, List.flatMap_cons]
    rw [hops, List.foldl_append]
    refine ⟨fun q hq => ?_, fun m hm => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨cs, (ih2 q.1 hn.1).trans hcs, hc⟩
      · exact ih1 q hq
    · simp only [List.map_cons, List.mem_cons, not_or] at hm
      rw [ih2 m hm.2, hframe m hm.1]

/-- What a relation asks depends only on the old map's entry of its name. -/
theorem relOps_local [DecidableEq γ] {old old' : List (κ × List γ)} {p : κ × List γ}
    (h : lookup old p.1 = lookup old' p.1) : relOps old p = relOps old' p := by
  unfold relOps; rw [h]

/-- So what a map asks depends only on the old map's entries of its relations' names. -/
theorem ops_local [DecidableEq γ] {old old' : List (κ × List γ)} :
    ∀ {new : List (κ × List γ)}, (∀ p ∈ new, lookup old p.1 = lookup old' p.1) → ops old new = ops old' new
  | [], _ => rfl
  | p :: rest, h => by
    have ih := ops_local (old := old) (old' := old') (new := rest) fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [ops, List.flatMap_cons] at ih ⊢
    rw [relOps_local (h p List.mem_cons_self), ih]

/-- A relation the old map holds with every place it has asks nothing. -/
theorem relOps_held [DecidableEq γ] {old : List (κ × List γ)} {p : κ × List γ} {oc : List γ}
    (h : lookup old p.1 = some oc) (hc : ∀ c ∈ p.2, c ∈ oc) : relOps old p = [] := by
  unfold relOps
  rw [h]
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro c hcp
  simpa using hc c hcp

/-- What one relation of the new map costs a host, against the old map: the creation of a relation of as many places
where the old map lacks its name, and otherwise a place added for each place its relation there lacks. -/
def relCost [DecidableEq γ] (cCreate : Nat → Nat) (cPlace : Nat) (old : List (κ × List γ)) (p : κ × List γ) : Nat :=
  match lookup old p.1 with
  | none => cCreate p.2.length
  | some oc => cPlace * (p.2.filter fun c => !oc.contains c).length

/-- The operations' cost at a host's cost for each is what each relation of the new map costs. -/
theorem ops_cost [DecidableEq γ] (cCreate : Nat → Nat) (cPlace : Nat) (old : List (κ × List γ)) :
    ∀ new : List (κ × List γ),
      ((ops old new).map (opCost cCreate cPlace)).sum = (new.map (relCost cCreate cPlace old)).sum
  | [] => rfl
  | p :: rest => by
    have ih := ops_cost cCreate cPlace old rest
    have hadd : ∀ (n : κ) (l : List γ),
        ((l.map (Op.addPlace n)).map (opCost cCreate cPlace)).sum = cPlace * l.length := by
      intro n l
      induction l with
      | nil => rfl
      | cons c l ihl =>
        simp only [List.map_cons, List.sum_cons, opCost, ihl, List.length_cons]
        rw [Nat.mul_succ]
        omega
    simp only [ops, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold relOps relCost
    cases lookup old p.1 with
    | none => simp [opCost]
    | some oc => simp only [hadd]

/-- An extension that keeps each relation of the old map, with its places, in the new map, each named once there:
applied to storage holding the old map, the operations leave it holding exactly the new map. -/
theorem ops_exact [DecidableEq γ] {old new : List (κ × List γ)} (hn : (new.map (·.1)).Nodup)
    (hkeep : ∀ p ∈ old, ∃ cs, (p.1, cs) ∈ new ∧ ∀ c ∈ p.2, c ∈ cs) (m : κ) :
    (lookup new m = none → lookup ((ops old new).foldl applyOp old) m = none) ∧
    ∀ cs', lookup new m = some cs' →
      ∃ cs, lookup ((ops old new).foldl applyOp old) m = some cs ∧ ∀ c, c ∈ cs ↔ c ∈ cs' := by
  obtain ⟨h1, h2⟩ := ops_apply (old := old) new old hn fun _ _ => rfl
  refine ⟨fun hm => ?_, fun cs' hm => ?_⟩
  · have hnm : m ∉ new.map (·.1) := fun hin => by
      have := lookup_isSome.mpr hin
      rw [hm] at this
      simp at this
    rw [h2 m hnm]
    cases ho : lookup old m with
    | none => rfl
    | some oc =>
      obtain ⟨cs, hcs, -⟩ := hkeep (m, oc) (lookup_mem ho)
      exact absurd (List.mem_map.mpr ⟨_, hcs, rfl⟩) hnm
  · obtain ⟨cs, hcs, hc⟩ := h1 (m, cs') (lookup_mem hm)
    refine ⟨cs, hcs, fun c => ⟨fun h => ?_, fun h => (hc c).mpr (Or.inl h)⟩⟩
    rcases (hc c).mp h with h | ⟨oc, ho, hco⟩
    · exact h
    · obtain ⟨cs'', hmem, hsub⟩ := hkeep (m, oc) (lookup_mem ho)
      have : lookup new m = some cs'' := lookup_of_mem hn hmem
      rw [hm] at this
      cases this
      exact hsub c hco

end Storage

/-! ### A scenario -/

/-- A fact type: its name, its role players in order, and the positions its uniqueness spans. -/
structure FT where
  name : String
  players : List String
  spans : List Nat

/-- A schema: the entity types (each identified by an id) and the fact types. -/
structure Schema where
  ents : List String
  fts : List FT

/-- The entity type a fact type is absorbed into: the player of the one role its uniqueness spans, if it spans one. -/
def absorbedInto (f : FT) : Option String :=
  match f.spans with
  | [i] => f.players[i]?
  | _ => none

/-- An entity type's relation: its id and a place for each fact type absorbed into it. -/
def relation (fts : List FT) (e : String) : List String :=
  "id" :: (fts.filter fun f => absorbedInto f == some e).map FT.name

/-- The fact types stored as relations of their own: a place for each role. -/
def own (fts : List FT) : List (String × List String) :=
  (fts.filter fun f => absorbedInto f == none).map fun f => (f.name, f.players)

/-- The relational map. -/
def rmap (s : Schema) : List (String × List String) := s.ents.map (fun e => (e, relation s.fts e)) ++ own s.fts

/-- Declare an entity type, with its first fact type. -/
def declare (s : Schema) (e : String) (f : FT) : Schema := ⟨s.ents ++ [e], s.fts ++ [f]⟩

/-- Add a fact type. -/
def addFact (s : Schema) (f : FT) : Schema := ⟨s.ents, s.fts ++ [f]⟩

/-- A functional fact type of an entity type: `E has V`, its uniqueness on the entity's role. -/
def has (e n : String) : FT := ⟨n, [e, n], [0]⟩

/-- A many-to-many fact type between two entity types: its uniqueness spans both roles. -/
def manyToMany (n a b : String) : FT := ⟨n, [a, b], [0, 1]⟩

def s0 : Schema := ⟨[], []⟩
def s1 : Schema := declare s0 "A" (has "A" "a1")
def s2 : Schema := addFact s1 (has "A" "a2")
def s3 : Schema := declare s2 "B" (has "B" "b1")
def s4 : Schema := addFact s3 (has "B" "b2")
def s5 : Schema := addFact s4 (manyToMany "AB" "A" "B")

/-- What each step asks of storage, in order. -/
def scenarioOps : List (Op String String) :=
  ops (rmap s0) (rmap s1) ++ ops (rmap s1) (rmap s2) ++ ops (rmap s2) (rmap s3) ++ ops (rmap s3) (rmap s4) ++
    ops (rmap s4) (rmap s5)

/-- Five operations: each entity type's relation with its id and first place, a place for each second fact type, and
the many-to-many fact type's own relation over both roles. -/
theorem scenario_ops :
    scenarioOps = [Op.createRelation "A" ["id", "a1"], Op.addPlace "A" "a2", Op.createRelation "B" ["id", "b1"],
      Op.addPlace "B" "b2", Op.createRelation "AB" ["A", "B"]] := by
  rfl

/-- Declaring B asks the same of storage whether or not A was declared first. -/
theorem b_independent :
    ops (rmap s2) (rmap s3) = ops (rmap s0) (rmap (declare s0 "B" (has "B" "b1"))) ∧
    ops (rmap s3) (rmap s4) = ops (rmap (declare s0 "B" (has "B" "b1")))
      (rmap (addFact (declare s0 "B" (has "B" "b1")) (has "B" "b2"))) := by
  exact ⟨rfl, rfl⟩

/-- In storage operations: three relations of two places created, two places added. -/
theorem scenario_registered (cCreate : Nat → Nat) (cPlace : Nat) :
    (scenarioOps.map (opCost cCreate cPlace)).sum = 3 * cCreate 2 + 2 * cPlace := by
  rw [scenario_ops]
  simp [opCost]
  omega

/-- A host's runtime for the scenario: its time per application `y` times the applications `x`, the storage
operations at its cost for each, and the reader's declaration rows (kE for each of the two entity types, kF for each
of the five fact types), each a row written at `cRow`. -/
def runtime (y x : Nat) (cCreate : Nat → Nat) (cPlace cRow kE kF : Nat) : Nat :=
  y * x + (scenarioOps.map (opCost cCreate cPlace)).sum + (2 * kE + 5 * kF) * cRow

theorem runtime_eq (y x : Nat) (cCreate : Nat → Nat) (cPlace cRow kE kF : Nat) :
    runtime y x cCreate cPlace cRow kE kF = y * x + 3 * cCreate 2 + 2 * cPlace + (2 * kE + 5 * kF) * cRow := by
  simp only [runtime, scenario_registered]
  omega

end RmapCost
