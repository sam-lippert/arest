import LambdaHost.Core.Close
/-
ATOMIC FACT TYPES. A fact is an instance of its fact type: its name and a value for each of the fact type's roles, in
position order. An elementary fact is an atomic proposition about the universe of discourse, which cannot be split into
simpler facts without losing information (Halpin, Information Modeling and Relational Databases, 2001, Section 3.3),
and a conceptual schema is made of the fact types of such facts.
A fact type's signature is its name and the nouns of the object types that play its roles (FactType); a population is
typed on a signature where every fact of a fact type the signature declares has a value for each of its roles, the
first fact type the signature declares of a name the one read (TypedOn).

TypedOn generalizes BinOn, which types a set of fact types as binary: BinOn B is TypedOn of the signature declaring each
fact type of B with two roles (binOn_iff_typedOn). Over a signature that declares, for each position of B, its fact type
with a role there (Covers), TypedOn gives PosOn (typedOn_posOn): each fact holds a value at each position of B. Closing
a typed population by rules and aggregates that derive, for each fact type the signature declares, facts of its arity
(RulesTyped, AggsTyped), as create does, leaves it typed (modelSpec_typedOn), so a state whose population is typed stays
typed under every create it commits. TypedOn is decided by typedB (typedB_iff), which the app's system program runs as
FFP definitions over its fact types loaded as cells of the state (Core.AST).

Not stated: that a value of a role is an instance of the object type that plays it, the signature reading no population
of object types; and the signature as facts of the schema, readC? reading none.
-/
namespace Core

/-- A fact type's signature: its name, and the noun of each object type playing one of its roles, in position order, as
its words. -/
structure FactType where
  name : String
  players : List (List String)
deriving DecidableEq, Repr

/-- The number of a fact type's roles. -/
def FactType.arity (ft : FactType) : Nat := ft.players.length

/-- The fact type a signature declares of a name: its first of that name. -/
def sigOf (fts : List FactType) (n : String) : Option FactType := fts.find? (·.name == n)

theorem sigOf_name {fts : List FactType} {n : String} {ft : FactType} (h : sigOf fts n = some ft) : ft.name = n := by
  simpa using List.find?_some h

/-- Every fact of a fact type the signature declares has a value for each of its roles; a fact of a fact type it does
not declare has as many as it has. -/
def TypedOn (fts : List FactType) (P : List Fact) : Prop :=
  ∀ f ∈ P, ∀ ft, sigOf fts f.1 = some ft → f.2.length = ft.arity

/-- Rules each of which derives facts of a fact type's arity where the signature declares it. -/
def RulesTyped (fts : List FactType) (R : List Join.JRule) : Prop :=
  ∀ r ∈ R, ∀ ft, sigOf fts r.head = some ft → r.out.length = ft.arity

/-- Aggregates each well formed, each of which derives facts of a fact type's arity where the signature declares it: a
value for each of its key's roles and one for the fold. -/
def AggsTyped (fts : List FactType) (A : List Agg.ARule) : Prop :=
  ∀ a ∈ A, a.WF ∧ ∀ ft, sigOf fts a.head = some ft → a.nkey + 1 = ft.arity

/-- Whether a fact is typed on a signature. -/
def factTypedB (fts : List FactType) (f : Fact) : Bool :=
  match sigOf fts f.1 with
  | some ft => f.2.length == ft.arity
  | none => true

/-- TypedOn, decided. -/
def typedB (fts : List FactType) (P : List Fact) : Bool := P.all (factTypedB fts)

theorem factTypedB_iff (fts : List FactType) (f : Fact) :
    factTypedB fts f = true ↔ ∀ ft, sigOf fts f.1 = some ft → f.2.length = ft.arity := by
  unfold factTypedB
  split
  · rename_i ft h
    simp only [beq_iff_eq]
    exact ⟨fun hl ft' h' => by rw [h] at h'; cases h'; exact hl, fun hf => hf ft h⟩
  · rename_i h
    simp [h]

theorem typedB_iff (fts : List FactType) (P : List Fact) : typedB fts P = true ↔ TypedOn fts P := by
  simp only [typedB, List.all_eq_true, factTypedB_iff, TypedOn]

theorem typedOn_append {fts : List FactType} {P Q : List Fact} (hP : TypedOn fts P) (hQ : TypedOn fts Q) :
    TypedOn fts (P ++ Q) := fun f hf => (List.mem_append.mp hf).elim (hP f) (hQ f)

theorem typedOn_sub {fts : List FactType} {P Q : List Fact} (hs : ∀ f ∈ Q, f ∈ P) (h : TypedOn fts P) :
    TypedOn fts Q := fun f hf => h f (hs f hf)

theorem typedOn_entered {fts : List FactType} (R : List Join.JRule) {P : List Fact} (h : TypedOn fts P) :
    TypedOn fts (entered R P) := typedOn_sub (entered_sub R P) h

/-! ## Closing keeps a population typed -/

theorem closeN_typedOn {fts : List FactType} (R : List Join.JRule) (hR : RulesTyped fts R) :
    ∀ k s, TypedOn fts s → TypedOn fts (closeN R k s)
  | 0, _, h => h
  | k + 1, s, h => by
    unfold closeN
    split
    · exact h
    · apply closeN_typedOn R hR k
      intro f hf ft hft
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf ft hft
      · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
        rw [(derive_shape hdr).2]
        exact hR r hr ft ((derive_shape hdr).1 ▸ hft)

theorem aggStep_typedOn {fts : List FactType} {A : List Agg.ARule} (hA : AggsTyped fts A) {P : List Fact}
    (h : TypedOn fts P) : TypedOn fts (aggStep A P) := by
  intro f hf ft hft
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf ft hft
  · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨he, hl⟩ := Agg.derive_arity a P (hA a ha).1 f hf
    rw [hl, (hA a ha).2 ft (he ▸ hft)]

theorem closeStrataA_typedOn {fts : List FactType} : ∀ (ps : List (List Join.JRule × List Agg.ARule)),
    (∀ p ∈ ps, RulesTyped fts p.1 ∧ AggsTyped fts p.2) → ∀ s, TypedOn fts s → TypedOn fts (closeStrataA ps s)
  | [], _, _, h => h
  | (Rk, _) :: rest, hp, _, h =>
    closeStrataA_typedOn rest (fun p hq => hp p (List.mem_cons_of_mem _ hq)) _
      (closeN_typedOn Rk (hp _ List.mem_cons_self).1 _ _ (aggStep_typedOn (hp _ List.mem_cons_self).2 h))

/-- Where every rule and aggregate derives, of each fact type the signature declares, facts of its arity, the model of
a typed population is typed. -/
theorem modelSpec_typedOn {fts : List FactType} {S : CSchema} (hR : RulesTyped fts S.rules)
    (hA : AggsTyped fts S.aggs) (s : List Fact) (h : TypedOn fts s) : TypedOn fts (modelSpec S s) :=
  closeStrataA_typedOn _ (fun _ hp => ⟨fun r hr => hR r ((mem_strataA hp).1 r hr),
    fun a ha => hA a ((mem_strataA hp).2 a ha)⟩) s h

/-! ## BinOn as a signature -/

/-- The signature declaring each fact type of B with two roles. -/
def binSig (B : List String) : List FactType := B.map fun n => ⟨n, [[], []]⟩

theorem sigOf_binSig (B : List String) (n : String) :
    sigOf (binSig B) n = if n ∈ B then some ⟨n, [[], []]⟩ else none := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    unfold sigOf binSig at ih ⊢
    rw [List.map_cons, List.find?_cons]
    by_cases hb : b = n
    · subst hb; simp
    · have hbn : (b == n) = false := by simpa using hb
      simp only [hbn, ih, List.mem_cons]
      by_cases hn : n ∈ bs <;> simp [hn, Ne.symm hb]

/-- BinOn B is typing on the signature that declares each fact type of B binary. -/
theorem binOn_iff_typedOn (B : List String) (P : List Fact) : BinOn B P ↔ TypedOn (binSig B) P := by
  constructor
  · intro h f hf ft hft
    rw [sigOf_binSig] at hft
    split at hft
    · rename_i hb
      cases hft
      exact h f hf hb
    · cases hft
  · intro h f hf hb
    exact h f hf ⟨f.1, [[], []]⟩ (by simp [sigOf_binSig, hb])

theorem rulesOn_iff_typed (B : List String) (R : List Join.JRule) : RulesOn B R ↔ RulesTyped (binSig B) R := by
  constructor
  · intro h r hr ft hft
    rw [sigOf_binSig] at hft
    split at hft
    · rename_i hb
      cases hft
      exact h r hr hb
    · cases hft
  · intro h r hr hb
    exact h r hr ⟨r.head, [[], []]⟩ (by simp [sigOf_binSig, hb])

theorem aggsOn_iff_typed (B : List String) (A : List Agg.ARule) : AggsOn B A ↔ AggsTyped (binSig B) A := by
  constructor
  · intro h a ha
    refine ⟨(h a ha).1, fun ft hft => ?_⟩
    rw [sigOf_binSig] at hft
    split at hft
    · rename_i hb
      cases hft
      simp [FactType.arity, (h a ha).2 hb]
    · cases hft
  · intro h a ha
    refine ⟨(h a ha).1, fun hb => ?_⟩
    have := (h a ha).2 ⟨a.head, [[], []]⟩ (by simp [sigOf_binSig, hb])
    simp [FactType.arity] at this
    omega

/-- A signature covers positions B where it declares the fact type of each, with a role at that position. -/
def Covers (fts : List FactType) (B : List (String × Nat)) : Prop :=
  ∀ bp ∈ B, ∃ ft, sigOf fts bp.1 = some ft ∧ bp.2 < ft.arity

/-- A population typed on a signature covering positions B holds a value at each of them. -/
theorem typedOn_posOn {fts : List FactType} {B : List (String × Nat)} (hc : Covers fts B) {P : List Fact}
    (h : TypedOn fts P) : PosOn B P := by
  intro f hf p hb
  obtain ⟨ft, hft, ha⟩ := hc (f.1, p) hb
  rw [h f hf ft hft]
  exact ha

end Core
