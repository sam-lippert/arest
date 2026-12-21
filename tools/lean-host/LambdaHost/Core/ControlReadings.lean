import LambdaHost.Core.Hierarchy
import LambdaHost.Core.RoleVerbalization

/- A checked reading for one family of statements about controls. Recover the fact type,
constrained role and any mandatory population before interpreting the result as a predicate
on populations. The round trip starts at FORML tokens. The lexer and native controls
are outside the claim. -/
namespace Core.ControlReadings
open Verbalization (Quant Words Segmenter parse verbalize wf vocabulary)

abbrev Roles := List (String × Nat)

structure Symbol where
  key : String
  role : Nat
  required : Option Roles
  deriving DecidableEq, Repr

/-- Use the same two projections as schemaOf. A missing mandatory projection must never turn
"exactly one" into "at most one". Both projections must identify the same role. -/
def resolve (objs : List Verbalization.Obj) : Verbalization.Obj → Option Symbol
  | o@(.quantified q ..) =>
    match ucOf objs o, mcOf objs o with
    | [(k, [j])], [] => if mandQ q then none else some ⟨k, j, none⟩
    | [(k, [j])], [(ps, f, i)] =>
      if mandQ q && k == f && j == i then some ⟨k, j, some ps⟩ else none
    | _, _ => none
  | _ => none

/-- Each player of any participating role has exactly one row in which it plays the required role. -/
def requiredAt (k : String) (j : Nat) (ps : Roles) (P : List Fact) : Prop :=
  ∀ fp ∈ ps, ∀ r, (fp.1, r) ∈ P → ∀ x, r[fp.2]? = some x →
    ∃ m, (k, m) ∈ P ∧ m[j]? = some x ∧ ∀ n, (k, n) ∈ P → n[j]? = some x → n = m

def meaning (u : Symbol) (P : List Fact) : Prop :=
  (∀ x y y', atRole u.role x y ∈ ofType P u.key → atRole u.role x y' ∈ ofType P u.key → y' = y) ∧
    ∀ ps, u.required = some ps → requiredAt u.key u.role ps P

/-- The two checks preceding interpretation fix both the full wording and the symbol.
The predicate recovered from the tokens must be the stated function on arbitrary populations. -/
def Witness (S : Segmenter) (objs : List Verbalization.Obj) (o : Verbalization.Obj)
    (k : String) (j : Nat) (req : Option Roles) : Prop :=
  let parsed := parse S (verbalize o)
  let law := fun P => (∀ x y y', atRole j x y ∈ ofType P k → atRole j x y' ∈ ofType P k → y' = y) ∧
    ∀ ps, req = some ps → requiredAt k j ps P
  parsed = some o ∧
    parsed.bind (resolve objs) = some ⟨k, j, req⟩ ∧
    (parsed.bind (resolve objs)).map meaning = some law ∧
    ∀ P, validSpec (schemaOf objs) P = true → law P

/-- Includes alternate readings. The role being constrained is the role the first noun
plays in the primary, which can be the second role. -/
def Resolved : Prop :=
  ∀ (S : Segmenter) (objs : List Verbalization.Obj) (q : Quant) (a p adj b t : Words) (k : String) (j : Nat),
    let o := Verbalization.Obj.quantified q a p adj b t
    wf S o = true → o ∈ objs → uniqQ q = true →
    firstRole (Join.resolve objs (qReading a p adj b t)) = some (k, j) →
    (mandQ q = true → (playedAll objs a).isEmpty = false) →
    Witness S objs o k j (if mandQ q then some (playedAll objs a) else none)

private theorem resolved : Resolved := by
  intro S objs q a p adj b t k j o hw ho hu hr hm
  let req := if mandQ q then some (playedAll objs a) else none
  have parsed := Verbalization.parse_verbalize S o hw
  have symbol : resolve objs o = some ⟨k, j, req⟩ := by
    cases h : mandQ q with
    | false => simp [o, resolve, ucOf, mcOf, mcOfIn, hu, hr, req, h]
    | true =>
      simp [o, resolve, ucOf, mcOf, mcOfIn, hu, hr, req, h, hm h]
  refine ⟨parsed, by rw [parsed, Option.bind_some, symbol], by rw [parsed, Option.bind_some, symbol]; rfl, ?_⟩
  have hf : (k, j, a, b) ∈ functionalsOf objs :=
    List.mem_flatMap.mpr ⟨o, ho, by simp [o, hu, hr]⟩
  intro P hv
  refine ⟨(functional_one objs hf P hv).1, ?_⟩
  intro ps hps fp hfp r hrow x hx
  split at hps
  · rename_i h
    cases hps
    have hmc : (playedAll objs a, k, j) ∈ (schemaOf objs).mcs :=
      mem_mcs.mpr (.inl ⟨q, a, p, adj, b, t, (k, j), ho, h, hm h, hr, rfl⟩)
    have huP := uc_of_valid_at hv (functional_uc objs hf)
    simp only [validSpec, Bool.and_eq_true, List.all_eq_true] at hv
    obtain ⟨m, hmem, hmx⟩ := (mcSpec_nil P _ k j).mp (hv.1.1.1.2 _ hmc) fp hfp r hrow x hx
    exact ⟨m, hmem, hmx, fun _ hn hnx => uc_unique huP (mem_ofType_of hn) (mem_ofType_of hmem)
      (by simp [hnx]) (hnx.trans hmx.symm)⟩
  · cases hps

/-- A quoted primary reading, with its two nouns in the vocabulary. Its key is
the one its declaration resolves to in the surrounding application. -/
def Primary (q : Quant) (a p b : Words) : Prop :=
  let S := vocabulary [a, b]
  let o := Verbalization.Obj.quantified q a p [] b []
  let r := qReading a p [] b []
  wf S o = true ∧ ∀ objs, o ∈ objs →
    (Verbalization.Obj.factType r false ∈ objs ∨ ∃ alts, Verbalization.Obj.readings r alts false ∈ objs) →
    ∃ k, ftKey objs r = some k ∧ Witness S objs o k 0 (if mandQ q then some (playedAll objs a) else none)

private theorem primary {q : Quant} {a p b : Words} (hu : uniqQ q = true)
    (hw : wf (vocabulary [a, b]) (.quantified q a p [] b []) = true) : Primary q a p b := by
  refine ⟨hw, ?_⟩
  intro objs ho hd
  obtain ⟨k, hk, _, hr⟩ := resolve_declared (objs := objs) (r := qReading a p [] b []) (by
    rcases hd with h | ⟨alts, h⟩
    · exact .inl ⟨false, h⟩
    · exact .inr ⟨alts, false, h⟩)
  refine ⟨k, hk, resolved _ _ _ _ _ _ _ _ _ _ hw ho hu hr ?_⟩
  intro _
  have played : (k, 0) ∈ playedAll objs a :=
    mem_playedAll.mpr ⟨_, hd, hk, by simp [qReading, Join.nounsOf], Join.isSubOf_refl _ _ _⟩
  simp [List.ne_nil_of_mem played]

structure Correct : Prop where
  fromConstraints : RoleVerbalization.Correct
  functional : Resolved
  submitKey : Primary .atMostOne ["Control"] ["has"] ["Submit", "Key"]
  title : Primary .exactlyOne ["Button"] ["has"] ["Title"]
  owner : Primary .exactlyOne ["Region"] ["belongs", "to"] ["MonoView"]

theorem correct : Correct :=
  ⟨RoleVerbalization.correct, resolved, primary (by decide) (by decide),
    primary (by decide) (by decide), primary (by decide) (by decide)⟩

end Core.ControlReadings
