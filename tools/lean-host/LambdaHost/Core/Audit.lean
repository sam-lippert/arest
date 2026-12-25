import LambdaHost.Core.Csdp
/-
WHAT A COMPILE SAYS OF THE DESIGN. The metamodel states deontic constraints over schemas: a uniqueness spans all roles of
its fact type but one at most (Halpin's n-1 rule), a fact type is objectified only where a uniqueness spans all of its
roles (Halpin 2020), a binary fact type both of whose roles one object type plays says how its pairs relate (Halpin's
ring question), an object type's reference mode isn't said again as a fact type, and a fact type marked derived has what
derives it. A schema that breaks one is accepted, and the compile names what breaks it. The first two are the checks Core.Csdp decides, here with the
constraints and fact types that fail them (short_nil, unspanned_nil), over an arity looked up once for each.
-/
namespace Core.Audit
open Verbalization (Words)

/-- The uniqueness constraints that leave two roles or more of their fact type outside. -/
def short (arity : String → Option Nat) (ucs : List (String × List Nat)) : List (String × List Nat) :=
  ucs.filter fun u => (arity u.1).any (shortKey · u.2)

/-- The objectified fact types with a uniqueness that doesn't span all of their roles. -/
def unspanned (arity : String → Option Nat) (ucs : List (String × List Nat)) (objectified : List String) :
    List String :=
  let part := ucs.filter fun u => (arity u.1).any fun n => !(List.range n).all fun i => u.2.contains i
  objectified.filter fun k => part.any fun u => u.1 == k

/-- Where a rule only passes the pairs of one fact type on to another: the two, the first before the second. -/
def passes (r : Join.JRule) : Option (String × String) :=
  match r.legs, r.out, r.cmps with
  | [⟨k, [.var 0, .var 1], false⟩], [.var 0, .var 1], [] => some (k, r.head)
  | _, _, _ => none

/-- The fact types a ring constraint says something of: each it spans, and each whose pairs a rule passes on to one it
spans. So a constraint that nothing descends from itself is one over the links the descent is derived from. -/
def ringedBy (R : List Join.JRule) (spanned : Std.HashSet String) : Std.HashSet String :=
  R.foldl (fun h r => match passes r with
    | some (k, g) => if spanned.contains g then h.insert k else h
    | none => h) spanned

/-- A pair of a fact type that a rule passes on is one of the fact type it is passed on to, so where that one holds no
pair of an instance with itself, neither does the first, and where it holds no pair and its inverse, the same. -/
theorem passes_sound {P : List Fact} {r : Join.JRule} {k g : String} (h : passes r = some (k, g)) {x y : String}
    (hP : (k, [x, y]) ∈ P) : (g, [x, y]) ∈ Join.derive P r := by
  obtain ⟨hd, out, legs, cmps⟩ := r
  unfold passes at h
  split at h
  · rename_i h1 h2 h3
    simp only at h1 h2 h3
    subst h1 h2 h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine (Join.mem_derive (fun l hl => ?_) ((Join.safeB_iff _).mp rfl) _).mpr
      ⟨fun i => if i = 0 then x else y, fun l hl => ?_, nofun, by simp [Join.ev]⟩
    · rw [List.mem_singleton.mp hl]
    · rw [List.mem_singleton.mp hl]; simpa [Join.ev] using hP
  · cases h

/-- The fact types marked derived that nothing derives. -/
def ruleless (marked : List String) (derives : String → Bool) : List String := marked.filter (!derives ·)

/-- The asserted fact types of two roles that one object type plays, with no ring constraint. -/
def ringless (fts : List (String × List Words)) (ringed derived : String → Bool) : List String :=
  fts.filterMap fun (k, ns) => match ns with
    | [a, b] => if a == b && !ringed k && !derived k then some k else none
    | _ => none

/-- The fact types that say an object type's reference mode again: the type and the mode's value type its two players,
and a uniqueness on the value's role alone. -/
def restated (fts : List (String × List Words)) (alone : String → Nat → Bool) (mode : Words → Words → Bool) :
    List String :=
  fts.filterMap fun (k, ns) => match ns with
    | [a, b] => if (mode a b && alone k 1) || (mode b a && alone k 0) then some k else none
    | _ => none

/-- The arity of a fact type a signature declares. -/
def arityOf (fts : List FactType) (k : String) : Option Nat := (sigOf fts k).map (·.arity)

/-- None is short exactly where the arity check passes. -/
theorem short_nil (fts : List FactType) (S : CSchema) : short (arityOf fts) S.ucs = [] ↔ arityB fts S = true := by
  unfold short arityB arityOf
  rw [List.filter_eq_nil_iff, List.all_eq_true]
  refine forall_congr' fun u => forall_congr' fun _ => ?_
  cases sigOf fts u.1 <;> simp

/-- An objectified fact type the signature declares is named exactly where Halpin's restriction fails. -/
theorem unspanned_iff (fts : List FactType) (S : CSchema) (ks : List String) {k : String} {ft : FactType}
    (hs : sigOf fts k = some ft) : k ∈ unspanned (arityOf fts) S.ucs ks ↔ k ∈ ks ∧ spanningB fts S k = false := by
  unfold unspanned spanningB arityOf
  simp only [List.mem_filter, hs, List.any_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ?_
  rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, rfl⟩ h
    have h := h u hu
    simp only [bne_self_eq_false, Bool.false_or] at h
    simp [hs] at hp
    obtain ⟨x, hx, hn⟩ := hp
    simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
    exact hn (h x hx)
  · intro h
    obtain ⟨u, h⟩ := Classical.not_forall.mp h
    obtain ⟨hu, h⟩ := Classical.not_imp.mp h
    simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true] at h
    refine ⟨u, ⟨hu, ?_⟩, h.1⟩
    rw [h.1, hs]
    simpa using h.2

/-- What is named is what fails the checks. -/
structure Given : Prop where
  short : ∀ (fts : List FactType) (S : CSchema), short (arityOf fts) S.ucs = [] ↔ arityB fts S = true
  spans : ∀ (fts : List FactType) (S : CSchema) (ks : List String) (k : String) (ft : FactType),
    sigOf fts k = some ft → (k ∈ unspanned (arityOf fts) S.ucs ks ↔ k ∈ ks ∧ spanningB fts S k = false)
  ringed : ∀ (P : List Fact) (r : Join.JRule) (k g x y : String), passes r = some (k, g) → (k, [x, y]) ∈ P →
    (g, [x, y]) ∈ Join.derive P r

theorem given : Given :=
  ⟨short_nil, fun fts S ks _ _ h => unspanned_iff fts S ks h, fun _ _ _ _ _ _ h hP => passes_sound h hP⟩

end Core.Audit
