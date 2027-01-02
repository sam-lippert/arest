import LambdaHost.Core.Join

/-!
# "some" introduces, "that" refers

A rule says `Person is a parent of some Person who is a parent of some Person` of three people: Halpin's "Subtyping
Revisited" (2008, figure 5) says a grandparent so, and in FORML 2 each "some" binds a variable of its own, which "that"
refers to. A join keys a variable by its noun and its number (Join.keyOf), so two nouns said alike are one variable. Here
each "some" before a noun already said without a number is given a number no other noun of the sentence has, and what a
join reads is what the sentence says (apart). A "that" after two such instances says neither, and the sentence is refused
until it numbers them (unclear).
-/
namespace Core.Apart
open Verbalization

/-- A role's term with its noun. -/
abbrev Said := Words × Term

/-- A variable said without a number: a term that neither has a number nor is held to a value. -/
def plain (t : Term) : Bool := t.sub.isNone && t.val.isNone

/-- A term that introduces an instance and leaves it without a number. -/
def introduces (t : Term) : Bool := t.q == .some && plain t

/-- Each term from the j-th on, one that introduces an instance of a noun already said numbered base + j. -/
def numbered (base : Nat) : List Words → Nat → List Said → List Term
  | _, _, [] => []
  | said, j, (n, t) :: L =>
    (if introduces t && said.contains n then { t with sub := some (base + j) } else t) ::
      numbered base (if plain t then n :: said else said) (j + 1) L

/-- The terms of an atom, each with its noun. -/
def termsOf (a : Atom) : List Said := a.ts.zipIdx.map fun (t, j) => (Join.nounAt a.r j, t)

/-- The atoms with these terms in place of their own, in order. -/
def withTerms : List Atom → List Term → List Atom
  | [], _ => []
  | a :: as, ts => { a with ts := ts.take a.ts.length } :: withTerms as (ts.drop a.ts.length)

/-- One more than each number the terms say. -/
def baseOf (L : List Said) : Nat := (L.map fun x => x.2.sub.getD 0).foldr max 0 + 1

/-- The atoms told apart, where the nouns said hold an instance each already. -/
def atomsApart (said : List Words) (as : List Atom) : List Atom :=
  let L := as.flatMap termsOf
  withTerms as (numbered (baseOf L) said 0 L)

/-- The nouns the consequents say with no quantifier and no number: a rule's own variables. -/
def bareOf (cs : List Atom) : List Words :=
  (cs.flatMap termsOf).filterMap fun (n, t) => if t.q == .bare && plain t then some n else none

/-- Antecedents and consequents told apart, the antecedents said first. -/
def ruleApart (cs : List Atom) (as : List (Bool × Atom)) : List Atom × List (Bool × Atom) :=
  let all := atomsApart (bareOf cs) (as.map (·.2) ++ cs)
  (all.drop as.length, (as.map (·.1)).zip (all.take as.length))

/-! ### What the numbers do -/

theorem numbered_length (base : Nat) : ∀ (said : List Words) (j : Nat) (L : List Said),
    (numbered base said j L).length = L.length
  | _, _, [] => rfl
  | _, _, _ :: L => by simp only [numbered, List.length_cons, numbered_length base _ _ L]

/-- A term keeps all but, where it introduces an instance, its number. -/
theorem numbered_keeps (base : Nat) : ∀ (said : List Words) (j : Nat) (L : List Said) (p : Nat) (x : Said),
    L[p]? = some x → ∃ t, (numbered base said j L)[p]? = some t ∧ t.q = x.2.q ∧ t.val = x.2.val ∧
      (t = x.2 ∨ (introduces x.2 = true ∧ t.sub = some (base + j + p)))
  | _, _, [], p, x, h => by simp at h
  | said, j, (n, t) :: L, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [numbered, List.getElem?_cons_zero, Option.some.injEq]
    split
    · next hc => exact ⟨_, rfl, rfl, rfl, Or.inr ⟨(Bool.and_eq_true _ _ ▸ hc).1, rfl⟩⟩
    · exact ⟨_, rfl, rfl, rfl, Or.inl rfl⟩
  | said, j, (n, t) :: L, p + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨t', h1, h2, h3, h4⟩ := numbered_keeps base (if plain t then n :: said else said) (j + 1) L p x h
    refine ⟨t', by simpa only [numbered, List.getElem?_cons_succ] using h1, h2, h3, h4.imp id fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
    rw [b]; congr 1; omega

/-- A noun said before keeps being said. -/
theorem numbered_fresh (base : Nat) : ∀ (said : List Words) (j : Nat) (L : List Said) (q : Nat) (n : Words) (t : Term),
    L[q]? = some (n, t) → introduces t = true → n ∈ said →
      ∃ t', (numbered base said j L)[q]? = some t' ∧ t'.sub = some (base + j + q)
  | _, _, [], q, n, t, h, _, _ => by simp at h
  | said, j, (n', t'') :: L, 0, n, t, h, hi, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨{ t'' with sub := some (base + j) }, ?_, rfl⟩
    simp only [numbered, List.getElem?_cons_zero, Option.some.injEq]
    rw [ite_eq_left (by simp [hi, hs])]
  | said, j, (n', t'') :: L, q + 1, n, t, h, hi, hs => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨t', h1, h2⟩ := numbered_fresh base (if plain t'' then n' :: said else said) (j + 1) L q n t h hi
      (by split <;> simp [hs])
    refine ⟨t', by simpa only [numbered, List.getElem?_cons_succ] using h1, ?_⟩
    rw [h2]; congr 1; omega

/-- "some" introduces an instance of its own: where the noun is said before, as a variable, no two of them have one
number. base exceeds every number the sentence says. -/
theorem some_introduces (base : Nat) (n : Words) (t₁ t₂ : Term) (hv : t₁.val = none) (hi : introduces t₂ = true)
    (L : List Said) : ∀ (said : List Words) (j : Nat), (∀ x ∈ L, ∀ k, x.2.sub = some k → k < base) →
      ∀ p q : Nat, p < q → L[p]? = some (n, t₁) → L[q]? = some (n, t₂) →
        ∃ s₁ s₂, (numbered base said j L)[p]? = some s₁ ∧ (numbered base said j L)[q]? = some s₂ ∧ s₁.sub ≠ s₂.sub := by
  induction L with
  | nil => intro _ _ _ p q _ h; simp at h
  | cons x L ih =>
    intro said j hb p q hpq h1 h2
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [List.getElem?_cons_succ] at h2
    cases p with
    | succ p =>
      rw [List.getElem?_cons_succ] at h1
      have := ih (if plain x.2 then x.1 :: said else said) (j + 1) (fun y hy => hb y (List.mem_cons_of_mem _ hy)) p q
        (by omega) h1 h2
      simpa only [numbered, List.getElem?_cons_succ] using this
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      have hn2 : t₂.sub = none := by
        simp only [introduces, plain, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
        exact hi.2.1
      cases hs : t₁.sub with
      | none =>
        have hp : plain t₁ = true := by simp [plain, hs, hv]
        obtain ⟨s₂, g1, g2⟩ := numbered_fresh base (if plain t₁ then n :: said else said) (j + 1) L q n t₂ h2 hi
          (by simp [hp])
        refine ⟨_, s₂, by rw [numbered, List.getElem?_cons_zero], by rw [numbered, List.getElem?_cons_succ]; exact g1, ?_⟩
        rw [g2]
        split
        · exact fun he => by have := Option.some.inj he; omega
        · rw [hs]; exact fun he => by cases he
      | some k =>
        have hk : k < base := hb _ List.mem_cons_self k hs
        obtain ⟨s₂, g1, -, -, g2⟩ := numbered_keeps base (if plain t₁ then n :: said else said) (j + 1) L q _ h2
        have hni : introduces t₁ = false := by simp [introduces, plain, hs]
        refine ⟨t₁, s₂, by rw [numbered, List.getElem?_cons_zero, hni]; rfl,
          by rw [numbered, List.getElem?_cons_succ]; exact g1, ?_⟩
        rw [hs]
        rcases g2 with g2 | ⟨-, g2⟩
        · rw [g2, hn2]; exact fun he => by cases he
        · rw [g2]; exact fun he => by have := Option.some.inj he; omega

theorem lt_baseOf {L : List Said} {x : Said} {k : Nat} (h : x ∈ L) (hk : x.2.sub = some k) : k < baseOf L := by
  unfold baseOf
  induction L with
  | nil => cases h
  | cons y L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [hk, Option.getD_some]; omega
    · have := ih h; omega

theorem withTerms_readings : ∀ (as : List Atom) (ts : List Term), (withTerms as ts).map (·.r) = as.map (·.r)
  | [], _ => rfl
  | a :: as, ts => by simp only [withTerms, List.map_cons, withTerms_readings as]

theorem withTerms_terms : ∀ (as : List Atom) (ts : List Term), ts.length = (as.flatMap (·.ts)).length →
    (withTerms as ts).flatMap (·.ts) = ts
  | [], ts, h => (List.length_eq_zero_iff.mp h).symm ▸ rfl
  | a :: as, ts, h => by
    simp only [List.flatMap_cons, List.length_append] at h
    simp only [withTerms, List.flatMap_cons]
    rw [withTerms_terms as (ts.drop a.ts.length) (by simp only [List.length_drop]; omega), List.take_append_drop]

theorem termsOf_length (a : Atom) : (termsOf a).length = a.ts.length := by simp [termsOf]

/-- The atoms told apart are the same readings, in order, with the same quantifiers and values, and each "some" of a
noun the atoms say before introduces an instance of its own: no term before it, held to no value, has its number. -/
theorem atomsApart_spec (said : List Words) (as : List Atom) :
    (atomsApart said as).map (·.r) = as.map (·.r) ∧
    (atomsApart said as).flatMap (·.ts) = numbered (baseOf (as.flatMap termsOf)) said 0 (as.flatMap termsOf) ∧
    (∀ (p : Nat) (x : Said), (as.flatMap termsOf)[p]? = some x →
      ∃ t, ((atomsApart said as).flatMap (·.ts))[p]? = some t ∧ t.q = x.2.q ∧ t.val = x.2.val ∧
        (t = x.2 ∨ introduces x.2 = true)) ∧
    ∀ (p q : Nat) (n : Words) (t₁ t₂ : Term), p < q → (as.flatMap termsOf)[p]? = some (n, t₁) →
      (as.flatMap termsOf)[q]? = some (n, t₂) → t₁.val = none → introduces t₂ = true →
        ∃ s₁ s₂, ((atomsApart said as).flatMap (·.ts))[p]? = some s₁ ∧
          ((atomsApart said as).flatMap (·.ts))[q]? = some s₂ ∧ s₁.sub ≠ s₂.sub := by
  have ht : (atomsApart said as).flatMap (·.ts) =
      numbered (baseOf (as.flatMap termsOf)) said 0 (as.flatMap termsOf) := by
    refine withTerms_terms as _ ?_
    rw [numbered_length, List.length_flatMap, List.length_flatMap]
    simp only [termsOf_length]
  refine ⟨withTerms_readings _ _, ht, fun p x h => ?_, fun p q n t₁ t₂ hpq h1 h2 hv hi => ?_⟩
  · obtain ⟨t, h1, h2, h3, h4⟩ := numbered_keeps (baseOf (as.flatMap termsOf)) said 0 _ p x h
    exact ⟨t, by rw [ht]; exact h1, h2, h3, h4.imp id (·.1)⟩
  · rw [ht]
    exact some_introduces _ n t₁ t₂ hv hi _ said 0 (fun x hx k hk => lt_baseOf hx hk) p q hpq h1 h2

/-! ### A "that" with two instances to refer to -/

/-- The nouns of which the terms introduce an instance where one is said before, among said or by a term before. -/
def saidAgain : List Words → List Said → List Words
  | _, [] => []
  | said, (n, t) :: L =>
    (if introduces t && said.contains n then [n] else []) ++ saidAgain (if plain t then n :: said else said) L

/-- Whether a term says "that" of a noun two instances of which stand said without a number: over the said and the denied
atoms in order, what a denied one introduces being its own. said holds the nouns said, twice those said again. A noun
with no quantifier is the rule's own variable. -/
def unclearIn : List Words → List Words → List (Bool × Atom) → Bool
  | _, _, [] => false
  | said, twice, (neg, a) :: as =>
    let L := termsOf a
    let again := saidAgain said L
    L.any (fun (n, t) => plain t && t.q == .that && twice.contains n) ||
      unclearIn (if neg then said else L.filterMap (fun (n, t) => if plain t then some n else none) ++ said)
        (if neg then twice else again ++ twice) as

/-- Whether a sentence refers to one of two instances and does not say which. -/
def unclear : Verbalization.Obj → Bool
  | .drule _ c as => unclearIn (bareOf [c]) [] (as ++ [(false, c)])
  | .jrule _ cs as => unclearIn (bareOf cs) [] (as ++ cs.map (false, ·))
  | .agg _ _ _ _ _ as => unclearIn [] [] as
  | .impossible _ as => unclearIn [] [] (as.map (false, ·))
  | .deontic _ o => unclear o
  | _ => false

/-! ### A sentence -/

/-- The atoms with their terms in place of what f makes of them, given the nouns said before. -/
def overTerms (f : List Said → List Term) (as : List Atom) : List Atom := withTerms as (f (as.flatMap termsOf))

/-- A sentence with its instances told apart. An aggregate names the role it takes by its noun, so its antecedents are
told apart among themselves alone. -/
def told : Verbalization.Obj → Verbalization.Obj
  | .drule i c as => match ruleApart [c] as with
    | ([c'], as') => .drule i c' as'
    | _ => .drule i c as
  | .jrule i cs as => let (cs', as') := ruleApart cs as; .jrule i cs' as'
  | .agg i c v f x as => .agg i c v f x ((as.map (·.1)).zip (atomsApart [] (as.map (·.2))))
  | .impossible d as => .impossible d (atomsApart [] as)
  | .deontic d o => .deontic d (told o)
  | o => o

/-- What the compiler reads a sentence as: with its instances told apart, unless it is unclear, which leaves it as it
was said and unclear still. -/
def apart (o : Verbalization.Obj) : Verbalization.Obj := if unclear o then o else told o

/-! ### Relative clauses

`some Person that is a parent of some Person` says "that" of the person just named, whichever others the sentence names.
The reader takes a relative clause as a fact of its own whose first role is the noun before the "that", with the number
it has (Verbalization.relAtoms_that). So that noun is given one before it is read, which stays where it tells an
instance from those said before. -/

/-- One more than each number the tokens say. -/
def above (ts : List Tok) : Nat := (ts.map fun | .sub k => k | _ => 0).foldr max 0 + 1

/-- The tokens with each noun before a relative "that" numbered, one from another, where it has no number. -/
def marked (base : Nat) (ts : List Tok) : List Tok :=
  (ts.zip (none :: ts.map some)).zipIdx.flatMap fun ((t, before), i) => match t, before with
    | .kw .that, some (.word w) => if relAfter (.word w) then [.sub (base + i), t] else [t]
    | _, _ => [t]

/-- The terms with the numbers from base on that marked gave, each kept where the term it is said of first introduces an
instance of a noun said before, and else taken off. kept holds those kept. -/
def settled (base : Nat) : List Words → List Nat → List Said → List Term
  | _, _, [] => []
  | said, kept, (n, t) :: L =>
    let k := t.sub.getD 0
    let bare := { t with sub := none }
    if k < base then t :: settled base (if plain t then n :: said else said) kept L
    else if kept.contains k then t :: settled base said kept L
    else if introduces bare && said.contains n then t :: settled base said (k :: kept) L
    else bare :: settled base (n :: said) kept L

/-- A sentence with the numbers marked gave settled. -/
def settle (base : Nat) : Verbalization.Obj → Verbalization.Obj
  | .drule i c as =>
    let all := overTerms (settled base (bareOf [c]) []) (as.map (·.2) ++ [c])
    .drule i ((all.drop as.length).headD c) ((as.map (·.1)).zip (all.take as.length))
  | .jrule i cs as =>
    let all := overTerms (settled base (bareOf cs) []) (as.map (·.2) ++ cs)
    .jrule i (all.drop as.length) ((as.map (·.1)).zip (all.take as.length))
  | .agg i c v f x as => .agg i c v f x ((as.map (·.1)).zip (overTerms (settled base [] []) (as.map (·.2))))
  | .impossible d as => .impossible d (overTerms (settled base [] []) as)
  | .deontic d o => .deontic d (settle base o)
  | o => o

/-- What a reader of relative clauses makes of the tokens, each "that" said of the noun before it. -/
def relatively (read : List Tok → Option Verbalization.Obj) (ts : List Tok) : Option Verbalization.Obj :=
  ((read (marked (above ts) ts)).map (settle (above ts))).orElse fun _ => read ts

/-- The nouns said with a number, each by its last word. -/
def numbers : List Tok → List (String × Nat)
  | .word w :: .sub k :: rest => (w, k) :: numbers rest
  | _ :: rest => numbers rest
  | [] => []

/-- A For-each that numbers two of its objects, `For each Person1, Person2 and Language, that Person1 judged that Person2
to have at most one Skill Level in that Language`, without the numbers, where the clause says each object listed once: a
uniqueness is over the roles, and each of these is one. -/
def listed (ts : List Tok) : Option (List Tok) :=
  match ts.dropWhile fun t => t matches .kw (.deon _) with
  | .kw .forEach :: rest =>
    let clause := (rest.reverse.takeWhile (· != .kw .comma)).reverse
    let list := numbers (rest.take (rest.length - clause.length))
    let said := numbers clause
    if !list.isEmpty && decide said.Nodup && list.all said.contains then some (ts.filter fun t => !(t matches .sub _))
    else none
  | _ => none

/-- It says the same words. -/
theorem listed_words {ts us : List Tok} (h : listed ts = some us) : us = ts.filter fun t => !(t matches .sub _) := by
  unfold listed at h
  split at h
  · simp only at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

/-- The sentences refused, each with the reason. -/
def faults (objs : List Verbalization.Obj) : List (Verbalization.Obj × String) :=
  (objs.filter unclear).map (·, "refers to one of two instances of a type and does not say which: number them")

/-- What telling apart does to the atoms of a sentence (atomsApart_spec), and that a sentence left alone is refused. -/
def Introduces : Prop :=
  (∀ (said : List Words) (as : List Atom),
    (atomsApart said as).map (·.r) = as.map (·.r) ∧
    (∀ (p : Nat) (x : Said), (as.flatMap termsOf)[p]? = some x →
      ∃ t, ((atomsApart said as).flatMap (·.ts))[p]? = some t ∧ t.q = x.2.q ∧ t.val = x.2.val ∧
        (t = x.2 ∨ introduces x.2 = true)) ∧
    ∀ (p q : Nat) (n : Words) (t₁ t₂ : Term), p < q → (as.flatMap termsOf)[p]? = some (n, t₁) →
      (as.flatMap termsOf)[q]? = some (n, t₂) → t₁.val = none → introduces t₂ = true →
        ∃ s₁ s₂, ((atomsApart said as).flatMap (·.ts))[p]? = some s₁ ∧
          ((atomsApart said as).flatMap (·.ts))[q]? = some s₂ ∧ s₁.sub ≠ s₂.sub) ∧
  ∀ (objs : List Verbalization.Obj) (o : Verbalization.Obj), o ∈ objs → apart o = told o ∨ ∃ why, (o, why) ∈ faults objs

theorem given : Introduces := by
  refine ⟨fun said as => ⟨(atomsApart_spec said as).1, (atomsApart_spec said as).2.2⟩, fun objs o ho => ?_⟩
  unfold apart
  split
  · next h => exact Or.inr ⟨_, List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, h⟩, rfl⟩⟩
  · exact Or.inl rfl

end Core.Apart
