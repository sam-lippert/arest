import LambdaHost.Core.InFull
import LambdaHost.Core.Close
import LambdaHost.Core.Wording
/-!
A RING WITHOUT CYCLES. No join over a fact type tests that it has no cycle, whose path can have any length. So an
acyclic ring constraint is read as what it says: `Domain is contained in Domain is acyclic` declares the derived fact
type `Domain is contained in Domain via traversals`, which holds of two Domains where one or more facts lead from the
one to the other, gives it its two rules, and says that this one is irreflexive (traversed, traversalObjs). The rules
closed over a population hold exactly those pairs (mem_traversed), so the irreflexive constraint holds of the closure
exactly where Halpin's acyclic one holds of the population (acyclic_traversed), and a violation says which object leads
back to itself.
-/
namespace Core.Cycles
open Verbalization (BReading Words Atom Term)

/-- The reading of the pairs that one or more facts in the reading r lead between. -/
def traversal (r : BReading) : BReading := { r with tail := r.tail ++ ["via", "traversals"] }

/-- The reading of an acyclic ring constraint: binary, one noun twice, in a reading that names a fact type. -/
def acyclicSaid (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → Option BReading
  | .ring .acyclic r | .deontic _ (.ring .acyclic r) =>
    match r.mids with
    | [m] => if m.2.2 == r.head && (res r).isSome then some r else none
    | _ => none
  | _ => none

/-- An acyclic ring constraint as it is tested: that no object leads back to itself. Any other sentence is as it is
said. -/
def traversed (res : BReading → Option (String × Option (List Nat × List Nat))) (o : Verbalization.Obj) :
    Verbalization.Obj :=
  match acyclicSaid res o, o with
  | some r, .deontic d _ => .deontic d (.ring .irreflexive (traversal r))
  | some r, _ => .ring .irreflexive (traversal r)
  | none, o => o

/-- The rules of a traversal: a fact leads from the one object to the other, or a traversal and then a fact. -/
def traversalObjs (r : BReading) : List Verbalization.Obj :=
  let v := fun (i : Nat) => ({ sub := some i } : Term)
  let that := fun (i : Nat) => ({ q := .that, sub := some i } : Term)
  let t := traversal r
  [.factType t true,
    .drule false ⟨t, [v 1, v 2]⟩ [(false, ⟨r, [that 1, that 2]⟩)],
    .drule false ⟨t, [v 1, v 2]⟩ [(false, ⟨t, [that 1, { q := .some, sub := some 3 }]⟩),
      (false, ⟨r, [that 3, that 2]⟩)]]

/-- What the acyclic ring constraints among sentences add to them. -/
def traversals (res : BReading → Option (String × Option (List Nat × List Nat))) (objs : List Verbalization.Obj) :
    List Verbalization.Obj :=
  (objs.filterMap (acyclicSaid res)).eraseDups.flatMap traversalObjs

/-- Every other sentence is as it is said. -/
theorem traversed_other {res : BReading → Option (String × Option (List Nat × List Nat))} {o : Verbalization.Obj}
    (h : acyclicSaid res o = none) : traversed res o = o := by
  simp [traversed, h]

/-- A sentence as the constraints that test it: an acyclic ring constraint as traversed; that at most one of several
facts of the same objects holds, `For each Entry and Account, at most one of the following holds: that Entry debits that
Account; that Entry credits that Account`, as that no two of them hold together; and any other as it is said. A choice
over the roles of one noun has tests of its own (choiceOf). -/
def restated (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → List Verbalization.Obj
  | .choiceOf .atMostOne (_ :: _) _ as => (pairsOf as).map fun p => .impossible false [p.1, p.2]
  | .deontic .obligatory (.choiceOf .atMostOne (_ :: _) _ as) => (pairsOf as).map fun p => .impossible true [p.1, p.2]
  | o => [traversed res o]

/-- What an acyclic ring constraint over a fact type is tested as. -/
theorem restated_acyclic {res : BReading → Option (String × Option (List Nat × List Nat))} {r : BReading}
    {m : Words × Words × Words} (hm : r.mids = [m]) (hn : m.2.2 = r.head) (hr : (res r).isSome = true) :
    restated res (.ring .acyclic r) = [.ring .irreflexive (traversal r)] := by
  simp [restated, traversed, acyclicSaid, hm, hn, hr]

/-- At most one of several facts holds where no two of them do. -/
theorem atMostOne_pairs {α : Type} (Q : α → Prop) : ∀ as : List α,
    (∀ p ∈ pairsOf as, ¬ (Q p.1 ∧ Q p.2)) ↔ as.Pairwise fun a b => ¬ (Q a ∧ Q b)
  | [] => by simp [pairsOf]
  | a :: as => by
    simp only [pairsOf, List.mem_append, List.mem_map, List.pairwise_cons, ← atMostOne_pairs Q as]
    constructor
    · exact fun h => ⟨fun b hb => h (a, b) (.inl ⟨b, hb, rfl⟩), fun p hp => h p (.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (⟨b, hb, rfl⟩ | hp)
      · exact h1 b hb
      · exact h2 p hp

/-- The two rules over the fact type k, whose closure is the fact type c. -/
def traversalRules (k c : String) : List Join.JRule :=
  [{ head := c, out := [.var 0, .var 1], legs := [rleg k 0 1] },
    { head := c, out := [.var 0, .var 1], legs := [rleg c 0 2, rleg k 2 1] }]

theorem mem_fact {P : List Fact} {k c : String} {f : Fact} :
    f ∈ Join.derive P { head := c, out := [.var 0, .var 1], legs := [rleg k 0 1] } ↔
      ∃ x y, (k, [x, y]) ∈ P ∧ f = (c, [x, y]) := by
  rw [mem_derive_bound (said := [rleg k 0 1]) (denied := [])
    ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
  simp only [List.mem_singleton, forall_eq, rleg, List.map_cons, List.map_nil, Join.ev, List.not_mem_nil,
    false_imp_iff, implies_true, true_and]
  exact ⟨fun ⟨σ, h, e⟩ => ⟨_, _, h, e⟩, fun ⟨x, y, h, e⟩ => ⟨fun i => if i = 0 then x else y, by simpa using ⟨h, e⟩⟩⟩

theorem mem_further {P : List Fact} {k c : String} {f : Fact} :
    f ∈ Join.derive P { head := c, out := [.var 0, .var 1], legs := [rleg c 0 2, rleg k 2 1] } ↔
      ∃ x y z, (c, [x, z]) ∈ P ∧ (k, [z, y]) ∈ P ∧ f = (c, [x, y]) := by
  rw [mem_derive_bound (said := [rleg c 0 2, rleg k 2 1]) (denied := [])
    ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
  simp only [List.mem_cons, forall_eq_or_imp, rleg, List.map_cons, List.map_nil, Join.ev, List.not_mem_nil,
    false_imp_iff, implies_true, true_and, and_true, and_assoc]
  exact ⟨fun ⟨σ, h1, h2, e⟩ => ⟨_, _, _, h1, h2, e⟩, fun ⟨x, y, z, h1, h2, e⟩ =>
    ⟨fun i => if i = 0 then x else if i = 1 then y else z, by simpa using ⟨h1, h2, e⟩⟩⟩

theorem traversal_denies (k c : String) (P Q : List Fact) : Join.DeniedIn (traversalRules k c) P Q := by
  intro r hr l hl hn
  simp only [traversalRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [rleg] at hl <;>
    first | (subst hl; simp at hn) | (rcases hl with rfl | rfl <;> simp at hn)

/-- The two rules closed over a population hold of two objects exactly where one or more facts lead from the one to the
other. -/
theorem mem_traversed {P : List Fact} {k c : String} (hP : ∀ vs, (c, vs) ∉ P) (x y : String) :
    (c, [x, y]) ∈ closeSpec (traversalRules k c) P ↔ Relation.TransGen (ringRel P k) x y := by
  have hk : k ≠ c ∨ ∀ vs, (k, vs) ∉ P := by
    by_cases h : k = c
    · exact Or.inr (h ▸ hP)
    · exact Or.inl h
  obtain ⟨hbase, hstep, hleast, -⟩ := close_least (traversalRules k c) P
  have closed : ∀ r ∈ traversalRules k c, ∀ f ∈ Join.derive (closeSpec (traversalRules k c) P) r,
      f ∈ closeSpec (traversalRules k c) P := fun r hr f hf => hstep f (mem_stepSpec.mpr (Or.inr ⟨r, hr, hf⟩))
  constructor
  · intro h
    classical
    let Q := (closeSpec (traversalRules k c) P).filter fun f =>
      decide (f ∈ P ∨ ∃ x y, f = (c, [x, y]) ∧ Relation.TransGen (ringRel P k) x y)
    have hQ : ∀ f, f ∈ Q ↔ f ∈ closeSpec (traversalRules k c) P ∧
        (f ∈ P ∨ ∃ x y, f = (c, [x, y]) ∧ Relation.TransGen (ringRel P k) x y) := by
      intro f; simp [Q]
    have hc : ∀ x y, (c, [x, y]) ∈ Q → Relation.TransGen (ringRel P k) x y := by
      intro x y hf
      rcases ((hQ _).mp hf).2 with hp | ⟨x', y', e, ht⟩
      · exact absurd hp (hP _)
      · simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
        exact e.1 ▸ e.2 ▸ ht
    have hkQ : ∀ x y, (k, [x, y]) ∈ Q → ringRel P k x y ∨ k = c := by
      intro x y hf
      rcases ((hQ _).mp hf).2 with hp | ⟨x', y', e, -⟩
      · exact Or.inl hp
      · exact Or.inr (congrArg Prod.fst e)
    have hin : (c, [x, y]) ∈ Q := by
      refine hleast Q (fun f hf => (hQ f).mpr ⟨hbase f hf, Or.inl hf⟩) (traversal_denies k c P Q) (fun f hf => ?_) _ h
      rcases mem_stepSpec.mp hf with hf | ⟨r, hr, hf⟩
      · exact hf
      · have hsub : f ∈ closeSpec (traversalRules k c) P :=
          closed r hr f (Join.derive_mono_denied (fun g hg => ((hQ g).mp hg).1)
            (fun l hl hn => absurd hn (by
              simp only [traversalRules, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> simp [rleg] at hl <;>
                first | (subst hl; simp) | (rcases hl with rfl | rfl <;> simp))) f hf)
        refine (hQ f).mpr ⟨hsub, Or.inr ?_⟩
        simp only [traversalRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · obtain ⟨a, b, h1, rfl⟩ := mem_fact.mp hf
          rcases hkQ a b h1 with h1 | rfl
          · exact ⟨a, b, rfl, .single h1⟩
          · exact ⟨a, b, rfl, hc a b h1⟩
        · obtain ⟨a, b, z, h1, h2, rfl⟩ := mem_further.mp hf
          rcases hkQ z b h2 with h2 | rfl
          · exact ⟨a, b, rfl, .tail (hc a z h1) h2⟩
          · exact ⟨a, b, rfl, (hc a z h1).trans (hc z b h2)⟩
    exact hc x y hin
  · intro h
    induction h with
    | single h => exact closed _ (by simp [traversalRules]) _ (mem_fact.mpr ⟨_, _, hbase _ h, rfl⟩)
    | tail _ h ih => exact closed _ (by simp [traversalRules]) _ (mem_further.mpr ⟨_, _, _, ih, hbase _ h, rfl⟩)

/-- That no object leads back to itself, asked of the closure, is Halpin's acyclic constraint of the population. -/
theorem acyclic_traversed {P : List Fact} {k c : String} (hP : ∀ vs, (c, vs) ∉ P) :
    (∀ f, ¬ ringViol (closeSpec (traversalRules k c) P) c .irreflexive f) ↔ ringHolds P k .acyclic := by
  rw [ringHolds_iff]
  exact forall_congr' fun x => not_congr (mem_traversed hP x x)

/-! ### No way around

Halpin's strongly intransitive constraint: where x bears the relation to y, no longer way leads from x to y. A way of two
or more facts is a traversal and then a fact, so the closure above tests it. -/

/-- That no fact in the reading r has a longer way between its two objects. -/
def noWayAround (duty : Bool) (r : BReading) : Verbalization.Obj :=
  let some_ := fun (i : Nat) => ({ q := .some, sub := some i } : Term)
  let that := fun (i : Nat) => ({ q := .that, sub := some i } : Term)
  .impossible duty [⟨r, [some_ 1, some_ 2]⟩, ⟨traversal r, [that 1, some_ 3]⟩, ⟨r, [that 3, that 2]⟩]

/-- Whether words end as a strongly intransitive constraint does, which the end of a fact type's reading is not. -/
def endsStrongly (is : List Wording.Item) : Bool := is.drop (is.length - 3) == [.w "is", .w "strongly", .w "intransitive"]

/-- `Part directly contains Part is strongly intransitive`, or an obligation of it, as the sentences that test it, given
the fact type that words say. -/
def strongly (said : List Wording.Item → Option BReading) (is : List Wording.Item) : Option (List Verbalization.Obj) := do
  let duty := Wording.after Wording.obligatory is
  let is := duty.getD is
  if !endsStrongly is then none else
  let r ← said (is.take (is.length - 3))
  match r.mids with
  | [m] => if m.2.2 == r.head then some (traversalObjs r ++ [noWayAround duty.isSome r]) else none
  | _ => none

/-- Where the closure of the facts stands beside them, the test finds two objects that a fact leads between and a way of
two or more facts too, and it finds all of those. -/
theorem strongly_traversed {P : List Fact} {k c : String} (hP : ∀ vs, (c, vs) ∉ P) (x y : String) :
    (ringRel P k x y ∧ ∃ z, (c, [x, z]) ∈ closeSpec (traversalRules k c) P ∧ ringRel P k z y) ↔
      ringRel P k x y ∧ ∃ z, Relation.TransGen (ringRel P k) x z ∧ ringRel P k z y :=
  and_congr_right fun _ => exists_congr fun z => and_congr_left fun _ => mem_traversed hP x z

end Core.Cycles
