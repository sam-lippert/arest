import LambdaHost.Core.Denied
/-!
ONE SUBJECT, SEVERAL PREDICATES. `that Person is retired and owns some Car` says two things of one person, and names no
fact type as it stands: `Person is retired and owns Car` is declared nowhere. Halpin and NORMA say a clause so, and mean
that the person is retired and that the same person owns some car. Such a clause is cut at its "and" into the clauses
the sentences declare, each said of the clause's own subject (cutIn), and one that a declared reading says whole stays
whole (parts_said). What is cut says what the clause says (says_read).

A clause may say of an instance only that there is one, or what it is: `some Car exists` and `that Person is a Customer`.
Each is what `is some` and `is that` say (membership).
-/
namespace Core.Conjoined
open Verbalization (BReading Words Atom Term)

/-- The subject of a clause, said again in the next: what "some" introduced is "that" one. -/
def again (t : Term) : Term := if t.q == .some then { t with q := .that } else t

/-- The ways to cut words in two at an "and" that words follow: the words before it and those after. -/
def halves : Words → List (Words × Words)
  | [] => []
  | w :: ws => (if w == "and" && !ws.isEmpty then [([], ws)] else []) ++ (halves ws).map fun p => (w :: p.1, p.2)

/-- The two clauses each "and" of a clause cuts it into, before one of its further roles or after the last: the one
before it, and the one after it, said of the same subject. -/
def cuts (a : Atom) : List (Atom × Atom) :=
  let subject := (a.ts.take 1).map again
  ((List.range a.r.mids.length).flatMap fun i => match a.r.mids[i]? with
    | some (t, adj, n) => (halves t).map fun (x, y) =>
        (⟨⟨a.r.head, a.r.mids.take i, x⟩, a.ts.take (i + 1)⟩,
          ⟨⟨a.r.head, (y, adj, n) :: a.r.mids.drop (i + 1), a.r.tail⟩, subject ++ a.ts.drop (i + 1)⟩)
    | none => []) ++
  (halves a.r.tail).map fun (x, y) => (⟨{ a.r with tail := x }, a.ts⟩, ⟨⟨a.r.head, [], y⟩, subject⟩)

/-- A clause as clauses the sentences know, where it is one or an "and" cuts it into such: the first cut that does. -/
def cutIn (known : Atom → Bool) : Nat → Atom → Option (List Atom)
  | 0, a => if known a then some [a] else none
  | n + 1, a => if known a then some [a] else
    (cuts a).findSome? fun p => if known p.1 then (cutIn known n p.2).map (p.1 :: ·) else none

/-- How often a reading says "and". -/
def ands (r : BReading) : Nat := r.tail.count "and" + (r.mids.map (·.1.count "and")).sum

/-- The clauses a clause says: itself, where none of its cuts is known. -/
def parts (known : Atom → Bool) (a : Atom) : List Atom := (cutIn known (ands a.r) a).getD [a]

/-- A clause the sentences know is one clause, whether it says "and" or not. -/
theorem parts_said {known : Atom → Bool} {a : Atom} (h : known a = true) : parts known a = [a] := by
  unfold parts
  cases ands a.r <;> simp [cutIn, h]

/-- Each clause one is cut into is known. -/
theorem cutIn_known {known : Atom → Bool} : ∀ (n : Nat) (a : Atom) (as : List Atom), cutIn known n a = some as →
    ∀ b ∈ as, known b = true
  | 0, a, as, h, b, hb => by
    unfold cutIn at h
    split at h
    · cases h; rw [List.mem_singleton.mp hb]; assumption
    · cases h
  | n + 1, a, as, h, b, hb => by
    unfold cutIn at h
    split at h
    · cases h; rw [List.mem_singleton.mp hb]; assumption
    · obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
      split at hp
      · rename_i hk
        obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp hp
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hk
        · exact cutIn_known n _ _ hc b hb
      · cases hp

/-- The clauses one is cut into hold together exactly where it does, where a clause that an "and" cuts holds exactly
where both its halves do. -/
theorem cutIn_holds {known : Atom → Bool} {Q : Atom → Prop}
    (hQ : ∀ a, known a = false → ∀ p ∈ cuts a, (Q a ↔ Q p.1 ∧ Q p.2)) : ∀ (n : Nat) (a : Atom) (as : List Atom),
    cutIn known n a = some as → ((∀ b ∈ as, Q b) ↔ Q a)
  | 0, a, as, h => by
    unfold cutIn at h
    split at h
    · cases h; exact ⟨fun h => h a List.mem_cons_self, fun h b hb => List.mem_singleton.mp hb ▸ h⟩
    · cases h
  | n + 1, a, as, h => by
    unfold cutIn at h
    split at h
    · cases h; exact ⟨fun h => h a List.mem_cons_self, fun h b hb => List.mem_singleton.mp hb ▸ h⟩
    · rename_i hk
      obtain ⟨p, hm, hp⟩ := List.exists_of_findSome?_eq_some h
      split at hp
      · obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp hp
        rw [hQ a (by simpa using hk) p hm, List.forall_mem_cons, cutIn_holds hQ n _ _ hc]
      · cases hp

/-- A clause that says only that an instance is there, or what it is, as the identity it says: `some Car exists` as
`some Car is that Car`, and `that Person is a Customer` as `that Person is some Customer`. Only of an object type whose
instances are filed, and where no value is said. -/
def membership (filed : Words → Bool) (a : Atom) : Option Atom :=
  match a with
  | ⟨⟨h, [], ["exists"]⟩, [t]⟩ =>
    if filed h && t.val.isNone then some ⟨⟨h, [(["is"], [], h)], []⟩, [t, { q := .that, sub := t.sub }]⟩ else none
  | ⟨⟨h, [(["is", "a"], [], n)], []⟩, ts⟩ | ⟨⟨h, [(["is", "an"], [], n)], []⟩, ts⟩ =>
    if filed n then some ⟨⟨h, [(["is"], [], n)], []⟩, ts.modify 1 fun t => { t with q := .some }⟩ else none
  | _ => none

/-- A clause as the sentences know it: itself, or the identity it says (membership). -/
def same (declared : BReading → Bool) (filed : Words → Bool) (a : Atom) : Atom :=
  if declared a.r then a else (membership filed a).getD a

/-- The clauses a clause says, each as the sentences know it. A denied one is one clause: that not both halves hold is no
denial of each. -/
def clauses (declared : BReading → Bool) (known : Atom → Bool) (filed : Words → Bool) (p : Bool × Atom) :
    List (Bool × Atom) :=
  if p.1 then [p] else
    (parts (fun a => known (same declared filed a)) p.2).map fun a => (false, same declared filed a)

/-- A sentence with each antecedent, and each consequent of more than one predicate, as the clauses it says. -/
def read (declared : BReading → Bool) (known : Atom → Bool) (filed : Words → Bool) : Denied.Said → Denied.Said
  | .rule i c as =>
    let ps := (as.map fun a => (a.1, bareAtom a.2)).flatMap (clauses declared known filed)
    match parts known (bareAtom c) with
    | cs@(_ :: _ :: _) => .jrule i cs ps
    | _ => if ps == as.map (fun a => (a.1, bareAtom a.2)) then .rule i c as else Denied.rule i (bareAtom c) ps
  | .drule i c as =>
    let ps := as.flatMap (clauses declared known filed)
    match parts known c with
    | cs@(_ :: _ :: _) => .jrule i cs ps
    | _ => .drule i c ps
  | .jrule i cs as => .jrule i (cs.flatMap (parts known)) (as.flatMap (clauses declared known filed))
  | .agg i c v f x as => .agg i c v f x (as.flatMap (clauses declared known filed))
  | .impossible d as =>
    .impossible d (((as.map ((false, ·))).flatMap (clauses declared known filed)).map (·.2))
  | .deontic d o => .deontic d (read declared known filed o)
  | o => o

section
variable {declared : BReading → Bool} {known : Atom → Bool} {filed : Words → Bool} {Q : Atom → Prop}
  (hk : ∀ a, declared a.r = true → known a = true)
  (hQ : ∀ a, declared a.r = false → ∀ p ∈ cuts a, (Q a ↔ Q p.1 ∧ Q p.2))
  (hS : ∀ a, Q (same declared filed a) ↔ Q a)
include hQ

theorem parts_hold {k : Atom → Bool} (hk : ∀ a, declared a.r = true → k a = true) (a : Atom) :
    (∀ b ∈ parts k a, Q b) ↔ Q a := by
  unfold parts
  cases h : cutIn k (ands a.r) a with
  | none => exact ⟨fun h => h a List.mem_cons_self, fun h b hb => List.mem_singleton.mp hb ▸ h⟩
  | some as =>
    exact cutIn_holds (fun a hn p hp => hQ a (Bool.eq_false_iff.mpr fun hd => by simp [hk a hd] at hn) p hp) _ _ _ h

include hk hS

/-- A clause's clauses hold together exactly where the clause does. -/
theorem clauses_hold (p : Bool × Atom) :
    (∀ q ∈ clauses declared known filed p, Denied.Holds Q q) ↔ Denied.Holds Q p := by
  obtain ⟨n, a⟩ := p
  unfold clauses
  cases n
  · simp only [Bool.false_eq_true, ite_false, List.forall_mem_map, Denied.holds_said, hS]
    exact parts_hold hQ (fun a hd => by simpa [same, hd] using hk a hd) a
  · simp

theorem all_hold (as : List (Bool × Atom)) :
    (∀ q ∈ as.flatMap (clauses declared known filed), Denied.Holds Q q) ↔ ∀ p ∈ as, Denied.Holds Q p := by
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h p hp => (clauses_hold hk hQ hS p).mp fun q hq => h q p hp hq,
    fun h q p hp hq => (clauses_hold hk hQ hS p).mpr (h p hp) q hq⟩

theorem rule_says {i : Bool} {as : List (Bool × Atom)} {c : Prop} :
    Denied.Rule Q i (as.flatMap (clauses declared known filed)) c ↔ Denied.Rule Q i as c := by
  unfold Denied.Rule
  rw [all_hold hk hQ hS]

/-- A sentence read so says what the sentence says, whichever clauses hold, where a clause of two predicates holds
exactly where both do, but for a declared one, and one that says what an instance is exactly where the identity does. -/
theorem says_read : ∀ o : Denied.Said, Denied.Says Q (read declared known filed o) ↔ Denied.Says Q o
  | .rule i c as => by
    unfold read
    dsimp only
    split
    · rename_i cs x y zs hc
      show Denied.Rule Q i _ (∀ c ∈ _, Q c) ↔ Denied.Rule Q i _ _
      rw [rule_says hk hQ hS, ← hc, parts_hold hQ hk]
    · split
      · exact Iff.rfl
      · rw [Denied.says_rule, rule_says hk hQ hS]
        exact Iff.rfl
  | .drule i c as => by
    unfold read
    dsimp only
    split
    · rename_i cs x y zs hc
      show Denied.Rule Q i _ (∀ c ∈ _, Q c) ↔ Denied.Rule Q i _ _
      rw [rule_says hk hQ hS, ← hc, parts_hold hQ hk]
    · exact rule_says hk hQ hS
  | .jrule i cs as => by
    show Denied.Rule Q i _ _ ↔ Denied.Rule Q i _ _
    rw [rule_says hk hQ hS]
    have : (∀ c ∈ cs.flatMap (parts known), Q c) ↔ ∀ c ∈ cs, Q c := by
      simp only [List.mem_flatMap, forall_exists_index, and_imp]
      exact ⟨fun h c hc => (parts_hold hQ hk c).mp fun b hb => h b c hc hb,
        fun h b c hc hb => (parts_hold hQ hk c).mpr (h c hc) b hb⟩
    rw [this]
  | .agg i c v f x as => all_hold hk hQ hS as
  | .impossible d as => by
    show (¬ ∀ a ∈ _, Q a) ↔ ¬ ∀ a ∈ as, Q a
    have h := all_hold hk hQ hS (as.map ((false, ·)))
    rw [List.forall_mem_map] at h
    simp only [Denied.holds_said] at h
    rw [← h, List.forall_mem_map]
    refine not_congr ⟨fun h q hq => ?_, fun h q hq => ?_⟩
    · obtain ⟨n, a⟩ := q
      have hn : n = false := by
        obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
        simp only [clauses, Bool.false_eq_true, ite_false] at hq
        obtain ⟨_, -, hq⟩ := List.mem_map.mp hq
        exact (congrArg Prod.fst hq).symm
      subst hn
      exact (Denied.holds_said Q a).mpr (h _ hq)
    · obtain ⟨n, a⟩ := q
      have hn : n = false := by
        obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
        simp only [clauses, Bool.false_eq_true, ite_false] at hq
        obtain ⟨_, -, hq⟩ := List.mem_map.mp hq
        exact (congrArg Prod.fst hq).symm
      subst hn
      exact (Denied.holds_said Q a).mp (h _ hq)
  | .deontic d o => says_read o
  | .fact .. | .factType .. | .readings .. | .entityType .. | .valueType .. | .subtype .. | .exclusiveSubtypes ..
  | .values .. | .quantified .. | .combination .. | .ring .. | .choice .. | .forEach .. | .disj .. | .choiceOf ..
  | .dataType .. | .possible .. | .objectifies .. => Iff.rfl
end

end Core.Conjoined
