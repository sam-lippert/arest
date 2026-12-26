import LambdaHost.Core.InFull
import LambdaHost.Core.Apart
/-!
A CLAUSE SAID WITH "NOT". `that Lamp is not dark` says that it is not true that the lamp is dark, and `that Room has no
Seat Count` that it is not true that the room has some. Where a sentence declares the fact type without the "not", such
a clause denies it (affirm). A fact type declared with "not" is a fact type of its own, and a clause that says it says
it (affirm_said).

A sentence whose consequent is denied says what never holds together: `If some Machine is faulty then that Machine is
not in use` is the prohibition of the two, and `Each Order that is not paid is not shipped` the subset said the other
way around, `If some Order is shipped then that Order is paid` (never, ruled). Whatever clauses hold, the sentence with
its denials says what the sentence says (denials_says).
-/
namespace Core.Denied
open Verbalization (BReading Words Atom Term)

/-- A sentence read. -/
abbrev Said := Verbalization.Obj

/-- What one does, said by the word for what several do: `own` gives `owns`. -/
def third (v : String) : String :=
  if v == "have" then "has"
  else if ["s", "x", "z", "ch", "sh", "o"].any (v.endsWith ·) then v ++ "es"
  else if v.endsWith "y" && !["ay", "ey", "oy", "uy"].any (v.endsWith ·) then String.ofList v.toList.dropLast ++ "ies"
  else v ++ "s"

/-- What was done, said by the word for doing it: `enroll` gives `enrolled`, where it is formed so. -/
def past (v : String) : List String :=
  [v ++ "ed", v ++ "d", String.ofList v.toList.dropLast ++ "ied", v ++ String.ofList v.toList.getLast?.toList ++ "ed"]

/-- The texts a predicate text denies: `is not dark` denies `is dark`, `does not own` denies `owns`, `did not pass`
denies `passed`, and `cannot open` denies `can open`. -/
def affirmed : Words → List Words
  | "does" :: "not" :: v :: rest => [third v :: rest]
  | "did" :: "not" :: v :: rest => (past v).map (· :: rest)
  | "cannot" :: rest => ["can" :: rest]
  | v :: "not" :: rest => [v :: rest]
  | v :: rest => (affirmed rest).map (v :: ·)
  | [] => []

/-- A text without the last "no" it says, before a noun or an adjective of one: `has no upper` gives `has upper`. -/
def withoutNo : Words → Option Words
  | [] => none
  | w :: ws => match withoutNo ws with
    | some rest => some (w :: rest)
    | none => if w == "no" then some ws else none

/-- The clauses a clause may deny: each has one text without its "not", or "some" where it says "no" before a noun, an
instance of its own, numbered from k on where it has no number. -/
def candidates (k : Nat) (a : Atom) : List Atom :=
  (affirmed a.r.tail).map (fun t => { a with r := { a.r with tail := t } }) ++
    (List.range a.r.mids.length).flatMap fun i => match a.r.mids[i]? with
      | some (t, adj, n) =>
        (affirmed t).map (fun t => { a with r := { a.r with mids := a.r.mids.set i (t, adj, n) } }) ++
          ((withoutNo t).map fun t =>
            ⟨{ a.r with mids := a.r.mids.set i (t, adj, n) },
              a.ts.modify (i + 1) fun u => { u with q := .some, sub := some (u.sub.getD (k + i)) }⟩).toList
      | none => []

/-- The clause a clause denies: none where its own reading is declared, and else the first of its candidates whose
reading is. -/
def affirm (declared : BReading → Bool) (k : Nat) (a : Atom) : Option Atom :=
  if (candidates k a).isEmpty || declared a.r || a.ts.any (·.q == .no) then none
  else (candidates k a).find? fun b => declared b.r

/-- A clause in a declared reading denies nothing, "not" or no "not". -/
theorem affirm_said {declared : BReading → Bool} {k : Nat} {a : Atom} (h : declared a.r = true) :
    affirm declared k a = none := by
  unfold affirm
  rw [h, Bool.or_true, Bool.true_or]
  rfl

/-- What a clause denies is said in a declared reading, and the clause's own is none. -/
theorem affirm_spec {declared : BReading → Bool} {k : Nat} {a b : Atom} (h : affirm declared k a = some b) :
    declared a.r = false ∧ declared b.r = true ∧ b ∈ candidates k a := by
  unfold affirm at h
  split at h
  · cases h
  · rename_i hc
    rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hc
    exact ⟨hc.1.2, List.find?_some (p := fun b : Atom => declared b.r) h, List.mem_of_find?_eq_some h⟩

/-- A resolver that reads a denied clause's reading as that of the clause it denies. -/
def resolved (res : BReading → Option (String × Option (List Nat × List Nat))) (r : BReading) :
    Option (String × Option (List Nat × List Nat)) :=
  match res r with
  | some k => some k
  | none => (affirm (fun r => (res r).isSome) 0 (bareAtom r)).bind fun b => res b.r

/-- A clause, said or denied, as the denial it is where it says "not". -/
def clauseOf (declared : BReading → Bool) (k : Nat) (p : Bool × Atom) : Bool × Atom :=
  match affirm declared k p.2 with
  | some b => (!p.1, b)
  | none => p

/-- Clauses, said or denied, each as the denial it is where it says "not", the instances they say "no" of numbered from
k on. -/
def clauses (declared : BReading → Bool) : Nat → List (Bool × Atom) → List (Bool × Atom)
  | _, [] => []
  | k, p :: ps => clauseOf declared k p :: clauses declared (k + p.2.ts.length) ps

/-- One more than each number the clauses say. -/
def free (as : List Atom) : Nat := Apart.baseOf (as.flatMap Apart.termsOf)

/-- A constraint as it is said, or as an obligation. -/
def obliged (d : Bool) (o : Said) : Said := if d then .deontic .obligatory o else o

/-- A rule, over bare nouns where none of its clauses binds one. -/
def rule (i : Bool) (c : Atom) (as : List (Bool × Atom)) : Said :=
  if c == bareAtom c.r && as.all (fun p => p.2 == bareAtom p.2.r) then .rule i c.r (as.map fun p => (p.1, p.2.r))
  else .drule i c as

/-- That clauses never hold together: the prohibition of them where none is denied, and else that the others give the
first of those that are. -/
def never (d : Bool) (ps : List (Bool × Atom)) : Option Said :=
  match ps.filter (·.1), ps.filter (!·.1) with
  | [], said => some (.impossible d (said.map (·.2)))
  | _ :: _, [] => none
  | m :: ms, said => some (obliged d (rule false m.2 (said ++ ms)))

/-- A clause as a mandatory constraint says it, its first role each object's and every other any value's: none where the
clause holds a role to a value, or says one instance twice. -/
def mandatory (a : Atom) : Option Atom :=
  let numbered := a.ts.zipIdx.filterMap fun (t, j) => t.sub.map (Join.nounAt a.r j, ·)
  if a.ts.all (·.val.isNone) && (a.ts.drop 1).all (·.q == .some) && decide numbered.Nodup then
    some ⟨a.r, {} :: a.r.mids.map fun _ => { q := .some }⟩
  else none

/-- That each object that plays a clause's first role is in such a fact. -/
def always (a : Atom) : Said :=
  match a.r.mids with
  | [(p, adj, b)] => .quantified .some a.r.head p adj b a.r.tail
  | _ => .disj true a.r.head [a]

/-- What a sentence says never holds: `It is impossible that some Tool was built in no Country` says that each tool was
built in some country, and any other that its clauses never hold together. -/
def impossible (d : Bool) : List (Bool × Atom) → Option Said
  | [(true, a)] => (mandatory a).map fun b => obliged d (always b)
  | ps => never d ps

/-- A rule with each clause that says "not" as a denial, where one does. A consequent that is denied never holds with
the antecedents, and an `if and only if` with one antecedent says that the one holds where the other does not. -/
def ruled (declared : BReading → Bool) (d i : Bool) (c : Atom) (as : List (Bool × Atom)) : Option Said :=
  let k := free (c :: as.map (·.2))
  let ps := clauses declared (k + c.ts.length) as
  match affirm declared k c, i, ps with
  | some b, true, [(n, a)] => some (obliged d (rule true b [(!n, a)]))
  | some _, true, _ => none
  | some b, false, ps => never d (ps ++ [(false, b)])
  | none, i, ps => if ps == as then none else some (obliged d (rule i c ps))

/-- A sentence with each clause that says "not" as the denial of the fact type declared without it. -/
def denials (declared : BReading → Bool) (o : Said) : Said :=
  match o with
  | .rule i c as => (ruled declared false i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2))).getD o
  | .deontic .obligatory (.rule i c as) =>
    (ruled declared true i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2))).getD o
  | .drule i c as => (ruled declared false i c as).getD o
  | .deontic .obligatory (.drule i c as) => (ruled declared true i c as).getD o
  | .jrule i cs as => .jrule i cs (clauses declared (free (cs ++ as.map (·.2))) as)
  | .deontic d (.jrule i cs as) => .deontic d (.jrule i cs (clauses declared (free (cs ++ as.map (·.2))) as))
  | .agg i c v f x as => .agg i c v f x (clauses declared (free (c :: as.map (·.2))) as)
  | .impossible d as =>
    let ps := clauses declared (free as) (as.map ((false, ·)))
    if ps.all (!·.1) then o else (impossible d ps).getD o
  | o => o

/-! ### What is said is not changed -/

/-- Whether a clause, said or denied, holds where Q says which clauses do. -/
def Holds (Q : Atom → Prop) (p : Bool × Atom) : Prop := if p.1 then ¬ Q p.2 else Q p.2

/-- What a rule says of the clauses that hold: the consequent does where all the antecedents do, and, for an `if and
only if`, only there. -/
def Rule (Q : Atom → Prop) (i : Bool) (as : List (Bool × Atom)) (c : Prop) : Prop :=
  if i then ((∀ p ∈ as, Holds Q p) ↔ c) else ((∀ p ∈ as, Holds Q p) → c)

/-- What a sentence says of the clauses that hold, for each instance of its variables: a rule, that its consequent does
with its antecedents; a prohibition, that not all of its clauses do; a mandatory constraint, that its clause does; an
aggregate, which instances it takes, those its antecedents all hold of; and an obligation, what it is over. -/
def Says (Q : Atom → Prop) : Said → Prop
  | .rule i c as => Rule Q i (as.map fun a => (a.1, bareAtom a.2)) (Q (bareAtom c))
  | .drule i c as => Rule Q i as (Q c)
  | .jrule i cs as => Rule Q i as (∀ c ∈ cs, Q c)
  | .agg _ _ _ _ _ as => ∀ p ∈ as, Holds Q p
  | .impossible _ as => ¬ ∀ a ∈ as, Q a
  | .quantified .some a p adj b t => Q ⟨⟨a, [(p, adj, b)], t⟩, [{}, { q := .some }]⟩
  | .disj _ _ [a] => Q a
  | .deontic _ o => Says Q o
  | _ => True

theorem holds_said (Q : Atom → Prop) (a : Atom) : Holds Q (false, a) ↔ Q a := by
  simp only [Holds, Bool.false_eq_true, ite_false]

theorem holds_denied (Q : Atom → Prop) (a : Atom) : Holds Q (true, a) ↔ ¬ Q a := by
  simp only [Holds, ite_true]

theorem says_obliged {Q : Atom → Prop} {d : Bool} {o : Said} : Says Q (obliged d o) ↔ Says Q o := by
  cases d <;> exact Iff.rfl

theorem says_rule {Q : Atom → Prop} {i : Bool} {c : Atom} {as : List (Bool × Atom)} :
    Says Q (rule i c as) ↔ Rule Q i as (Q c) := by
  unfold rule
  split
  · rename_i h
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hc, ha⟩ := h
    have e : (as.map fun p => (p.1, p.2.r)).map (fun a => (a.1, bareAtom a.2)) = as := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id as]
      exact List.map_congr_left fun p hp => congrArg (Prod.mk p.1) (beq_iff_eq.mp (ha _ hp)).symm
    show Rule Q i _ (Q (bareAtom c.r)) ↔ _
    rw [e, ← hc]
  · exact Iff.rfl

theorem always_says {Q : Atom → Prop} {a b : Atom} (h : mandatory a = some b) : Says Q (always b) ↔ Q b := by
  unfold mandatory at h
  simp only at h
  split at h
  · cases h
    obtain ⟨⟨hd, mids, tl⟩, ts⟩ := a
    unfold always
    dsimp only
    split
    · exact Iff.rfl
    · exact Iff.rfl
  · cases h

section
variable {declared : BReading → Bool} {Q : Atom → Prop} (hQ : ∀ k a b, affirm declared k a = some b → (Q a ↔ ¬ Q b))
include hQ

/-- A clause as the denial it is holds where the clause does. -/
theorem clauseOf_holds (k : Nat) (p : Bool × Atom) : Holds Q (clauseOf declared k p) ↔ Holds Q p := by
  obtain ⟨n, a⟩ := p
  unfold clauseOf
  cases h : affirm declared k a with
  | none => exact Iff.rfl
  | some b =>
    have hb := hQ _ _ _ h
    cases n
    · exact (holds_denied Q b).trans (hb.symm.trans (holds_said Q a).symm)
    · exact (holds_said Q b).trans
        (Classical.not_not.symm.trans
          ((not_congr hb).symm.trans (holds_denied Q a).symm))

theorem clauses_hold : ∀ (k : Nat) (as : List (Bool × Atom)),
    (∀ p ∈ clauses declared k as, Holds Q p) ↔ ∀ p ∈ as, Holds Q p
  | _, [] => Iff.rfl
  | k, p :: ps => by
    simp only [clauses, List.mem_cons, forall_eq_or_imp, clauseOf_holds hQ, clauses_hold _ ps]
end

/-- Clauses hold where those said do and those denied do not. -/
theorem hold_parted (Q : Atom → Prop) (ps : List (Bool × Atom)) :
    (∀ p ∈ ps, Holds Q p) ↔ (∀ p ∈ ps.filter (·.1), ¬ Q p.2) ∧ ∀ p ∈ ps.filter (!·.1), Q p.2 := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
      obtain ⟨n, a⟩ := p
      cases hc
      exact (holds_denied Q a).mp (h _ hp)
    · obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
      obtain ⟨n, a⟩ := p
      cases n
      · exact (holds_said Q a).mp (h _ hp)
      · cases hc
  · rintro ⟨h1, h2⟩ ⟨n, a⟩ hp
    cases n
    · exact (holds_said Q a).mpr (h2 _ (List.mem_filter.mpr ⟨hp, rfl⟩))
    · exact (holds_denied Q a).mpr (h1 _ (List.mem_filter.mpr ⟨hp, rfl⟩))

/-- That clauses never hold together is said by the prohibition of them, and by the subset. -/
theorem never_says {d : Bool} {ps : List (Bool × Atom)} {o : Said} (h : never d ps = some o) (Q : Atom → Prop) :
    Says Q o ↔ ¬ ∀ p ∈ ps, Holds Q p := by
  have yes : ∀ p, p ∈ ps.filter (·.1) → p.1 = true := fun p hp => (List.mem_filter.mp hp).2
  have no : ∀ p, p ∈ ps.filter (!·.1) → p.1 = false := fun p hp => by simpa using (List.mem_filter.mp hp).2
  rw [hold_parted]
  unfold never at h
  split at h
  · rename_i hd
    cases h
    rw [hd]
    refine not_congr ⟨fun h => ⟨fun p hp => absurd hp List.not_mem_nil, fun p hp => h _ (List.mem_map_of_mem hp)⟩,
      fun h a ha => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact h.2 p hp
  · cases h
  · rename_i m ms hd _
    cases h
    rw [says_obliged]
    have hs : (∀ p ∈ ps.filter (!·.1) ++ ms, Holds Q p) ↔
        (∀ p ∈ ps.filter (!·.1), Q p.2) ∧ ∀ p ∈ ms, ¬ Q p.2 := by
      constructor
      · intro h
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · have h0 := h p (List.mem_append_left _ hp)
          have h1 := no p hp
          obtain ⟨n, a⟩ := p
          cases h1
          exact (holds_said Q a).mp h0
        · have h0 := h p (List.mem_append_right _ hp)
          have h1 := yes p (hd ▸ List.mem_cons_of_mem _ hp)
          obtain ⟨n, a⟩ := p
          cases h1
          exact (holds_denied Q a).mp h0
      · rintro ⟨h1, h2⟩ p hp
        rcases List.mem_append.mp hp with hp | hp
        · have h0 := h1 p hp
          have h3 := no p hp
          obtain ⟨n, a⟩ := p
          cases h3
          exact (holds_said Q a).mpr h0
        · have h0 := h2 p hp
          have h3 := yes p (hd ▸ List.mem_cons_of_mem _ hp)
          obtain ⟨n, a⟩ := p
          cases h3
          exact (holds_denied Q a).mpr h0
    rw [says_rule]
    show ((∀ p ∈ ps.filter (!·.1) ++ ms, Holds Q p) → Q m.2) ↔ _
    rw [hs, hd]
    constructor
    · rintro h ⟨h1, h2⟩
      exact h1 m List.mem_cons_self (h ⟨h2, fun p hp => h1 p (List.mem_cons_of_mem _ hp)⟩)
    · rintro h ⟨h1, h2⟩
      refine Classical.byContradiction fun hm => h ⟨fun p hp => ?_, h1⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hm
      · exact h2 p hp

/-- What never holds is said by the sentence with its denials. -/
theorem impossible_says {Q : Atom → Prop} (hR : ∀ a b, mandatory a = some b → (Q b ↔ Q a)) {d : Bool}
    {ps : List (Bool × Atom)} {o : Said} (h : impossible d ps = some o) : Says Q o ↔ ¬ ∀ p ∈ ps, Holds Q p := by
  unfold impossible at h
  split at h
  · rename_i a
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [says_obliged]
    refine ((always_says hb).trans (hR _ _ hb)).trans ⟨fun h h' => (holds_denied Q a).mp (h' _ List.mem_cons_self) h, fun h => ?_⟩
    refine Classical.byContradiction fun ha => h fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (holds_denied Q a).mpr ha
    · cases hp
  · exact never_says h Q

section
variable {declared : BReading → Bool} {Q : Atom → Prop} (hQ : ∀ k a b, affirm declared k a = some b → (Q a ↔ ¬ Q b))
include hQ

/-- A rule with its denials says what the rule says. -/
theorem ruled_says {d i : Bool} {c : Atom} {as : List (Bool × Atom)} {o : Said}
    (h : ruled declared d i c as = some o) : Says Q o ↔ Rule Q i as (Q c) := by
  have hc := clauses_hold hQ (free (c :: as.map (·.2)) + c.ts.length) as
  unfold ruled at h
  simp only at h
  split at h
  · rename_i b n a hb hp
    cases h
    rw [hp] at hc
    rw [says_obliged, says_rule]
    have hca := hQ _ _ _ hb
    show ((∀ p ∈ [(!n, a)], Holds Q p) ↔ Q b) ↔ ((∀ p ∈ as, Holds Q p) ↔ Q c)
    rw [← hc, hca]
    have one : ∀ p : Bool × Atom, (∀ q ∈ [p], Holds Q q) ↔ Holds Q p := fun p =>
      ⟨fun h => h p List.mem_cons_self, fun h q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h
        · cases hq⟩
    rw [one, one]
    have flip : Holds Q (!n, a) ↔ ¬ Holds Q (n, a) := by
      cases n
      · exact (holds_denied Q a).trans (not_congr (holds_said Q a).symm)
      · exact (holds_said Q a).trans
          (Classical.not_not.symm.trans (not_congr (holds_denied Q a).symm))
    rw [flip]
    constructor
    · intro h
      exact ⟨fun h1 h2 => h.mpr h2 h1, fun h1 => Classical.byContradiction fun h2 => h1 (h.mp h2)⟩
    · intro h
      exact ⟨fun h1 => Classical.byContradiction fun h2 => h1 (h.mpr h2), fun h1 h2 => h.mp h2 h1⟩
  · cases h
  · rename_i b hb
    rw [never_says h Q]
    have hca := hQ _ _ _ hb
    show _ ↔ ((∀ p ∈ as, Holds Q p) → Q c)
    rw [← hc, hca]
    constructor
    · intro h h1 h2
      refine h fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact h1 p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact (holds_said Q b).mpr h2
        · cases hp
    · intro h h1
      exact h (fun p hp => h1 p (List.mem_append_left _ hp))
        ((holds_said Q b).mp (h1 _ (List.mem_append_right _ List.mem_cons_self)))
  · split at h
    · cases h
    · cases h
      rw [says_obliged, says_rule]
      unfold Rule
      rw [hc]

/-- A sentence with its denials says what the sentence says, whichever clauses hold, where a clause that says "not" of
a declared fact type holds exactly where the fact type's own does not, and a clause as a mandatory constraint says it
where the clause does. -/
theorem denials_says (hR : ∀ a b, mandatory a = some b → (Q b ↔ Q a)) (o : Said) :
    Says Q (denials declared o) ↔ Says Q o := by
  unfold denials
  split
  · rename_i i c as
    cases h : ruled declared false i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2)) with
    | none => exact Iff.rfl
    | some o' => exact ruled_says hQ h
  · rename_i i c as
    cases h : ruled declared true i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2)) with
    | none => exact Iff.rfl
    | some o' => exact ruled_says hQ h
  · rename_i i c as
    cases h : ruled declared false i c as with
    | none => exact Iff.rfl
    | some o' => exact ruled_says hQ h
  · rename_i i c as
    cases h : ruled declared true i c as with
    | none => exact Iff.rfl
    | some o' => exact ruled_says hQ h
  · show Rule Q _ _ _ ↔ Rule Q _ _ _
    unfold Rule
    rw [clauses_hold hQ _ _]
  · show Rule Q _ _ _ ↔ Rule Q _ _ _
    unfold Rule
    rw [clauses_hold hQ _ _]
  · exact clauses_hold hQ _ _
  · rename_i d as
    simp only
    split
    · exact Iff.rfl
    · cases h : impossible d (clauses declared (free as) (as.map ((false, ·)))) with
      | none => exact Iff.rfl
      | some o' =>
        refine (impossible_says hR h).trans (not_congr ((clauses_hold hQ _ _).trans ⟨fun h a ha => ?_, fun h p hp => ?_⟩))
        · exact (holds_said Q a).mp (h _ (List.mem_map_of_mem ha))
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
          exact (holds_said Q a).mpr (h a ha)
  · exact Iff.rfl
end

end Core.Denied
