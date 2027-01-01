import LambdaHost.Core.JoinCore
import LambdaHost.Verbalization
/-
A PARSED RULE AS A JOIN. Core.JoinCore says what a rule as a join (JRule) means; this module compiles a parsed FORML 2
rule (Verbalization.Obj.drule) into one.

jruleOf compiles a parsed rule: its atoms' readings name the fact types (ftKey, or an alternate reading's primary with
its roles placed), each term's noun and subscript name its variable, and a quoted value is a value. An atom that says
one instance is another (`that Patient is some Person`) links its second term to its first where neither is a value
(links), and a term takes the variable its links lead it to, the first where it is linked to several (varKey), and is a
leg over the more specific noun's population: an instance is an instance of its type and of every supertype, and every
instance is an Object Type Instance, so where the two nouns are related by subtyping, or one is Object Type Instance,
being both is being in the more specific one. A said one is a leg of instance-of (isLegIn), which the population holds
a fact of for each instance of a type but a value type; another names the noun's population itself (typeKey), which no
population holds facts of, so a rule with such a leg is not run. Of a noun whose members the readings say (`Message is
Case`, a fact type of two roles that hold one instance), the leg is that fact type's (memberFact). Where a said fact
already binds that variable in a role of the more specific type, the identity needs only the link
(witnessedIdentityIn). An antecedent in a reading no fact type declares, saying a comparison between two roles
(`Timestamp1 < Timestamp2`, `is at most`, `exceeds`), is a comparison the assignment's values must satisfy, and a
denied one is the complement; values compare as numbers where both are decimal numerals of at most eighteen digits,
else as text. The said antecedents are joined first and the denied ones after, so a denied antecedent reads the terms
the said ones bind, and a term only it names is any value (`it is not true that A has some B`), as is a term said "no",
which opens a denied antecedent and is keyed apart from every other term (keyOf_eq), so the antecedent holds where no
value of it makes its atom a fact (`no Status is initial in that State Machine Definition`). The rule compiled is the
one its atoms say (jruleOf_spec): its head the consequent's leg; its legs the antecedents' apart from comparisons and
witnessed identities, each said or denied as the antecedent is (anteLeg_spec), the said ones first; and its comparisons
the antecedents' that compare values, each between its two terms' arguments, a denied one its complement (holds_not). A
leg is its reading's fact type with the arguments placed in that fact type's order, or else a subtype atom's instance
in the more specific noun's population (atomLeg_spec); an argument is its term's value where the term has one, and else
the term's variable (argsOf_getElem?); and two terms share a variable exactly where their keys, each its noun and
subscript, are the same once taken through the rule's subtype links, each from an atom's second term to its first, a
term linked to several taken to the first (argsOf_var, varKey), and where no atom says one instance is another, a
term's variable is its key (varKey_links_nil). These pieces are characterized: a term's key, its atom's noun at its
role, set apart where the term is said "no", and its subscript (keyOf_eq, nounAt_zero, nounAt_succ), and its variable,
that key taken along the first link from it, then the first from where that leads, through at most as many links as the
rule has (varKey_eq, follow_zero, follow_succ); a rule's links, one for each of its subtype atoms of two terms, neither
a value, in the order the atoms are said (links_eq, linkOf_some); a subtype atom (subAtom_some) over the pairs the
subtype sentences declare, in the order they are said (subPairs_eq, subPairOf_some), the subtype relation through them
(isSubOf_zero, isSubOf_succ) and the object type every instance is one of (instanceNoun_eq); a comparison atom
(cmpAtom_some) and the verbs that say a comparison (cmpVerb_some); and the leg of an instance's membership in a noun's
population, a fact of the fact type that says its members (saidMembers, ancestorsIn, mem_supersIn, mem_ancestorsIn) or
else of instance-of (memberLeg_some, instOfReading).
-/
namespace Core
open Verbalization (BReading)

/-- The nouns the sentences declare value types. -/
def valueNouns (objs : List Verbalization.Obj) : List Verbalization.Words :=
  objs.filterMap fun o => match o with
    | .valueType n => some n
    | _ => none

/-- The declared readings, in the order declared. -/
def declared (objs : List Verbalization.Obj) : List BReading :=
  objs.filterMap fun o =>
    match o with
    | .factType r _ => some r
    | .readings r _ _ => some r
    | _ => none

/-- A word as lambda names a fact type with it: each part between its hyphens with its first letter a capital, the
hyphens dropped (`sub-machine`, SubMachine). -/
def capWord (w : String) : String :=
  String.join ((w.splitOn "-").map fun p => match p.toList with
    | c :: cs => String.ofList (c.toUpper :: cs)
    | [] => "")

/-- A reading's Pascal name, the name lambda gives the fact type it declares: its words, each as capWord spells it,
joined (`User has Email`, UserHasEmail). -/
def pascalOf (r : BReading) : String := String.join (r.words.map capWord)

/-- The objectifications the readings declare, in the order declared: each the reading it objectifies and the noun of
the object type it makes. -/
def objectified (objs : List Verbalization.Obj) : List (BReading × Verbalization.Words) :=
  objs.filterMap fun o =>
    match o with
    | .objectifies n r => some (r, n)
    | _ => none

/-- A declared reading's name: where an object type objectifies its fact type, that type's noun, its words as capWord
spells them joined, as lambda's reader gives the fact type an objectification renames its objectifier's name
(`Constraint Span objectifies "Constraint spans Role"`, ConstraintSpan); else its Pascal name. At most one object type
objectifies a fact type (core.md), so a reading's first objectification is its one. -/
def nameOf (os : List (BReading × Verbalization.Words)) (r : BReading) : String :=
  match os.lookup r with
  | some n => String.join (n.map capWord)
  | none => pascalOf r

/-- Whether a declared reading is named by its name (nameOf) among the declared readings ds, over the objectifications
os: the name holds no space, and no other reading of ds has it. -/
def pascalOK (os : List (BReading × Verbalization.Words)) (ds : List BReading) (r : BReading) : Bool :=
  !(nameOf os r).toList.contains ' ' && ds.all fun b => nameOf os b != nameOf os r || b == r

/-- The name of the fact type a reading at place i among the declared readings ds declares: its name where that names
it alone (pascalOK), else its place after "FT ", which holds a space as no name nameOf gives does. -/
def ftName (os : List (BReading × Verbalization.Words)) (ds : List BReading) (r : BReading) (i : Nat) : String :=
  if pascalOK os ds r then nameOf os r else "FT " ++ Nat.repr i

/-- A declared reading's fact type name: ftName at its first place among the declared readings, over the readings'
objectifications. -/
def ftKey (objs : List Verbalization.Obj) (r : BReading) : Option String :=
  ((declared objs).idxOf? r).map (ftName (objectified objs) (declared objs) r)

end Core

namespace Core.Join
open Finiteness

/-! ### Alternate readings

A fact type declared `A R B / B S A` says the same roles in each reading, each reading in its own order. A fact said in
an alternate names the fact of the primary's order: p takes each of the alternate's positions to the primary's role with
its noun, and q is its inverse. Where a noun repeats, the nouns do not say which of its roles a position is: in a ring,
a binary fact type of one noun, each position takes the noun's last untaken role, so that the alternate is the inverse
reading (Core.permOf_ring), as a ring's alternate is to be said (one said in the same order is read as the inverse too),
and in a fact type of more than two roles there is no placement (Core.permOf_unsettled). Where the alternate's nouns are
the primary's in some order and the fact type has at most two roles or distinct nouns, there is a placement
(Core.permOf_complete). Both are checked when they are built (permB, and each position's noun the same in both
readings), and then saying a fact in the alternate and placing it in the primary's order are inverses (alt_fact): the
values said in the alternate name exactly one fact of the fact type, and saying that fact in the alternate gives those
values back. -/

/-- The values in the primary's order of values said in the alternate's: the j-th is the one said at q's j-th. -/
def toPrim {β : Type} [Inhabited β] (q : List Nat) (vs : List β) : List β := q.map fun k => vs[k]?.getD default

/-- A fact's values said in the alternate's order: the k-th is the fact's at p's k-th. -/
def toAlt {β : Type} [Inhabited β] (p : List Nat) (f : List β) : List β := p.map fun j => f[j]?.getD default

/-- p and q are inverse permutations of n positions. -/
def permB (n : Nat) (p q : List Nat) : Bool :=
  p.length == n && q.length == n &&
    (List.range n).all (fun k => match p[k]? with | some j => q[j]? == some k | none => false) &&
    (List.range n).all (fun j => match q[j]? with | some k => p[k]? == some j | none => false)

theorem permB_spec {n : Nat} {p q : List Nat} (h : permB n p q = true) :
    p.length = n ∧ q.length = n ∧ (∀ k (hk : k < p.length), q[p[k]]? = some k) ∧
      (∀ j (hj : j < q.length), p[q[j]]? = some j) := by
  simp only [permB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩ := h
  refine ⟨hp, hq, ?_, ?_⟩
  · intro k hk
    have := h1 k (hp ▸ hk)
    rw [List.getElem?_eq_getElem hk] at this
    simpa using this
  · intro j hj
    have := h2 j (hq ▸ hj)
    rw [List.getElem?_eq_getElem hj] at this
    simpa using this

theorem lt_of_getElem?_some {β : Type} {l : List β} {i : Nat} {x : β} (h : l[i]? = some x) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact hi
  · rw [List.getElem?_eq_none hi] at h; cases h

/-- Placing the values in the primary's order and saying them in the alternate's gives them back. -/
theorem toAlt_toPrim {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {vs : List β}
    (hv : vs.length = n) : toAlt p (toPrim q vs) = vs := by
  obtain ⟨hp, hq, h1, _⟩ := permB_spec h
  apply List.ext_getElem (by simp [toAlt, hp, hv])
  intro k hk _
  have hk : k < p.length := by simpa [toAlt] using hk
  simp only [toAlt, List.getElem_map]
  have hqk := h1 k hk
  have hj : p[k] < q.length := lt_of_getElem?_some hqk
  rw [List.getElem?_eq_getElem hj] at hqk
  simp only [Option.some.injEq] at hqk
  simp [toPrim, List.getElem?_eq_getElem hj, hqk, List.getElem?_eq_getElem (show k < vs.length by omega)]

/-- Saying a fact in the alternate's order and placing it in the primary's gives the fact back. -/
theorem toPrim_toAlt {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {f : List β}
    (hf : f.length = n) : toPrim q (toAlt p f) = f := by
  obtain ⟨hp, hq, _, h2⟩ := permB_spec h
  apply List.ext_getElem (by simp [toPrim, hq, hf])
  intro j hj _
  have hj : j < q.length := by simpa [toPrim] using hj
  simp only [toPrim, List.getElem_map]
  have hpj := h2 j hj
  have hk : q[j] < p.length := lt_of_getElem?_some hpj
  rw [List.getElem?_eq_getElem hk] at hpj
  simp only [Option.some.injEq] at hpj
  simp [toAlt, List.getElem?_eq_getElem hk, hpj, List.getElem?_eq_getElem (show j < f.length by omega)]

/-- An alternate reading names the primary's facts: the values said in it name exactly one fact of the fact type's
arity, the one placed in the primary's order, and saying that fact in the alternate gives the values back. -/
theorem alt_fact {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {vs : List β}
    (hv : vs.length = n) :
    toAlt p (toPrim q vs) = vs ∧ (toPrim q vs).length = n ∧
      ∀ f : List β, f.length = n → toAlt p f = vs → f = toPrim q vs := by
  obtain ⟨_, hq, _, _⟩ := permB_spec h
  refine ⟨toAlt_toPrim h hv, by simp [toPrim, hq], ?_⟩
  intro f hf e
  rw [← e, toPrim_toAlt h hf]

/-- The nouns of a reading's roles, in its order. -/
def nounsOf (r : Verbalization.BReading) : List Verbalization.Words := r.head :: r.mids.map (·.2.2)

/-- For each of the alternate's nouns in turn, the primary's role with that noun not yet taken, the last where it
repeats. -/
def assign (prim : List Verbalization.Words) : List Verbalization.Words → List Nat → Option (List Nat)
  | [], acc => some acc.reverse
  | w :: ws, acc =>
    match ((List.range prim.length).filter fun j => prim[j]? == some w && !acc.contains j).getLast? with
    | some j => assign prim ws (j :: acc)
    | none => none

/-- The alternate's positions in the primary's order, and the inverse, where the fact type has at most two roles or
distinct nouns and each position has the noun of the primary's role it is placed at: a position takes the role with its
noun, and where a noun repeats, the noun's last untaken role (assign), which places a ring's alternate as its inverse
reading. -/
def permOf (prim alt : Verbalization.BReading) : Option (List Nat × List Nat) :=
  let n := (nounsOf prim).length
  match assign (nounsOf prim) (nounsOf alt) [] with
  | none => none
  | some p =>
    let q := (List.range n).map p.idxOf
    if permB n p q && (List.range n).all (fun k => (nounsOf alt)[k]? == (p[k]?.bind fun j => (nounsOf prim)[j]?)) &&
        (decide (n ≤ 2) || decide (nounsOf prim).Nodup)
    then some (p, q) else none

/-- The placement permOf answers is a pair of inverse permutations of the primary's roles. -/
theorem permOf_permB {prim alt : Verbalization.BReading} {p q : List Nat} (h : permOf prim alt = some (p, q)) :
    permB (nounsOf prim).length p q = true := by
  unfold permOf at h
  split at h
  · cases h
  · rename_i p' _
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact hc.1.1
    · cases h

/-- A reading's fact type, with the placement when it is an alternate. -/
def resolve (objs : List Verbalization.Obj) (r : Verbalization.BReading) :
    Option (String × Option (List Nat × List Nat)) :=
  match ftKey objs r with
  | some k => some (k, none)
  | none =>
    (objs.flatMap fun o => match o with
      | .readings prim as _ => as.map (prim, ·)
      | _ => []).findSome? fun pa =>
        if pa.2 = r then (ftKey objs pa.1).bind fun k => (permOf pa.1 pa.2).map fun pq => (k, some pq) else none

instance : Inhabited Arg := ⟨.var 0⟩

/-- Arguments in their fact type's order: an alternate's placed in the primary's. -/
def placed (pq : Option (List Nat × List Nat)) (args : List Arg) : List Arg :=
  match pq with
  | none => args
  | some (_, q) => toPrim q args

/-! ### A parsed rule as a join -/

open Verbalization in
/-- The noun of an atom's role: the reading's head for the first, each middle's noun after. -/
def nounAt (r : BReading) : Nat → Words
  | 0 => r.head
  | k + 1 => (r.mids[k]?.map (·.2.2)).getD []

open Verbalization in
/-- The noun of an atom's first role is its reading's head. -/
theorem nounAt_zero (r : BReading) : nounAt r 0 = r.head := rfl

open Verbalization in
/-- The noun of the role after an atom's k-th middle is that middle's noun, and none where the reading has no k-th
middle. -/
theorem nounAt_succ (r : BReading) (k : Nat) : nounAt r (k + 1) = (r.mids[k]?.map (·.2.2)).getD [] := rfl

open Verbalization in
/-- A term's key: its noun and subscript, the noun set apart where the term is said "no", by an empty word before it,
which no declared noun holds, so that term's variable is no other term's. -/
def keyOf (a : Atom) (j : Nat) (t : Term) : Words × Option Nat :=
  (if t.q = .no then "" :: nounAt a.r j else nounAt a.r j, t.sub)

open Verbalization in
/-- A term's key is its atom's noun at its role, set apart where the term is said "no", and its subscript. -/
theorem keyOf_eq (a : Atom) (j : Nat) (t : Term) :
    keyOf a j t = (if t.q = .no then "" :: nounAt a.r j else nounAt a.r j, t.sub) := rfl

/-- The subtype pair a sentence declares, (subtype, supertype): a subtype sentence's, and no other sentence's. -/
def subPairOf : Verbalization.Obj → Option (Verbalization.Words × Verbalization.Words)
  | .subtype a b => some (a, b)
  | _ => none

/-- The declared subtype pairs, in the order the sentences are said. -/
def subPairs (objs : List Verbalization.Obj) : List (Verbalization.Words × Verbalization.Words) :=
  objs.filterMap subPairOf

/-- The declared subtype pairs are the pairs the sentences declare, in the order they are said. -/
theorem subPairs_eq (objs : List Verbalization.Obj) : subPairs objs = objs.filterMap subPairOf := rfl

/-- A sentence declares a subtype pair exactly where it is the subtype sentence of that subtype and supertype. -/
theorem subPairOf_some {o : Verbalization.Obj} {p : Verbalization.Words × Verbalization.Words} :
    subPairOf o = some p ↔ o = .subtype p.1 p.2 := by
  obtain ⟨x, y⟩ := p
  cases o <;> simp [subPairOf]

/-- Whether a is b or one of its subtypes, through at most n of the pairs. -/
def isSubOf (ps : List (Verbalization.Words × Verbalization.Words)) :
    Nat → Verbalization.Words → Verbalization.Words → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || ps.any fun p => p.1 == a && isSubOf ps n p.2 b

/-- Through no pair, a is b or one of its subtypes exactly where it is b. -/
theorem isSubOf_zero (ps : List (Verbalization.Words × Verbalization.Words)) (a b : Verbalization.Words) :
    isSubOf ps 0 a b = (a == b) := rfl

/-- Through n + 1 pairs, a is b or one of its subtypes where it is b, or where a pair makes a a subtype of a type
that is b or one of its subtypes through n. -/
theorem isSubOf_succ (ps : List (Verbalization.Words × Verbalization.Words)) (n : Nat) (a b : Verbalization.Words) :
    isSubOf ps (n + 1) a b = (a == b || ps.any fun p => p.1 == a && isSubOf ps n p.2 b) := rfl

/-- The object type every instance is one of. -/
def instanceNoun : Verbalization.Words := ["Object", "Type", "Instance"]

/-- The object type every instance is one of is Object Type Instance. -/
theorem instanceNoun_eq : instanceNoun = ["Object", "Type", "Instance"] := rfl

open Verbalization in
/-- An atom that says an instance is an instance (`that Patient is some Person`), over the subtype pairs sp: its two
nouns' more specific one, where one is the other or a subtype of it, or the other is the object type every instance is
one of; and one that says what an instance is identified by (`that Customer is identified by that Email Address`), whose
instance is its first noun's: an instance is its identifier, so its two terms are one variable. -/
def subAtomIn (sp : List (Words × Words)) (a : Atom) : Option (Words × Words) :=
  match a.r with
  | ⟨h, [(["is"], [], n)], []⟩ =>
    if isSubOf sp sp.length h n || n == instanceNoun then some (h, h)
    else if isSubOf sp sp.length n h || h == instanceNoun then some (h, n)
    else none
  | ⟨h, [(["is", "identified", "by"], [], _)], []⟩ => some (h, h)
  | _ => none

open Verbalization in
/-- subAtomIn over the subtype pairs the sentences declare. -/
def subAtom (objs : List Verbalization.Obj) (a : Atom) : Option (Words × Words) := subAtomIn (subPairs objs) a

open Verbalization in
/-- An atom read `h is n` is a subtype atom where h is n, or a subtype of n through at most as many pairs as the subtype
sentences declare, or n is the object type every instance is one of, its instance then in h's population; and else
where n is such a subtype of h, or h is that object type, its instance then in n's; and an atom read `h is identified by
n` is one, its instance in h's. No other atom is one. -/
theorem subAtom_some {objs : List Verbalization.Obj} {a : Atom} {p : Words × Words} :
    subAtom objs a = some p ↔ (∃ h n, a.r = ⟨h, [(["is"], [], n)], []⟩ ∧
      (((isSubOf (subPairs objs) (subPairs objs).length h n = true ∨ n = instanceNoun) ∧ p = (h, h)) ∨
       (¬(isSubOf (subPairs objs) (subPairs objs).length h n = true ∨ n = instanceNoun) ∧
        (isSubOf (subPairs objs) (subPairs objs).length n h = true ∨ h = instanceNoun) ∧ p = (h, n)))) ∨
      ∃ h n, a.r = ⟨h, [(["is", "identified", "by"], [], n)], []⟩ ∧ p = (h, h) := by
  unfold subAtom subAtomIn
  split
  · rename_i h n heq
    rw [heq]
    have key : ∀ h' n', (BReading.mk h [(["is"], [], n)] [] = BReading.mk h' [(["is"], [], n')] []) ↔
        h = h' ∧ n = n' := by
      intro h' n'; simp
    have other : ¬∃ h' n', BReading.mk h [(["is"], [], n)] [] =
        BReading.mk h' [(["is", "identified", "by"], [], n')] [] ∧ p = (h', h') := by
      rintro ⟨h', n', he, -⟩; simp at he
    rw [or_iff_left other]
    split
    · rename_i c1
      simp only [Bool.or_eq_true, beq_iff_eq] at c1
      constructor
      · intro hp; cases hp; exact ⟨h, n, rfl, Or.inl ⟨c1, rfl⟩⟩
      · rintro ⟨h', n', he, hc⟩
        obtain ⟨rfl, rfl⟩ := (key h' n').mp he
        rcases hc with ⟨_, rfl⟩ | ⟨hn, _⟩
        · rfl
        · exact absurd c1 hn
    · rename_i c1
      simp only [Bool.or_eq_true, beq_iff_eq] at c1
      split
      · rename_i c2
        simp only [Bool.or_eq_true, beq_iff_eq] at c2
        constructor
        · intro hp; cases hp; exact ⟨h, n, rfl, Or.inr ⟨c1, c2, rfl⟩⟩
        · rintro ⟨h', n', he, hc⟩
          obtain ⟨rfl, rfl⟩ := (key h' n').mp he
          rcases hc with ⟨hn, _⟩ | ⟨_, _, rfl⟩
          · exact absurd hn c1
          · rfl
      · rename_i c2
        simp only [Bool.or_eq_true, beq_iff_eq] at c2
        constructor
        · intro hp; cases hp
        · rintro ⟨h', n', he, hc⟩
          obtain ⟨rfl, rfl⟩ := (key h' n').mp he
          rcases hc with ⟨hn, _⟩ | ⟨_, hn, _⟩
          · exact absurd hn c1
          · exact absurd hn c2
  · rename_i h n heq
    rw [heq]
    constructor
    · intro hp; cases hp; exact Or.inr ⟨h, n, rfl, rfl⟩
    · rintro (⟨h', n', he, -⟩ | ⟨h', n', he, rfl⟩)
      · simp at he
      · simp only [BReading.mk.injEq] at he
        rw [he.1]
  · rename_i hne hni
    constructor
    · intro hp; cases hp
    · rintro (⟨h', n', he, _⟩ | ⟨h', n', he, _⟩)
      · exact absurd he (hne h' n')
      · exact absurd he (hni h' n')

/-- An object type's population, as a fact type: a unary fact for each of its instances. -/
def typeKey (n : Verbalization.Words) : String := "OT " ++ " ".intercalate n

/-- A key taken to the one it is said to be, through at most n links. -/
def follow {κ : Type} [BEq κ] (al : List (κ × κ)) : Nat → κ → κ
  | 0, k => k
  | n + 1, k => match al.lookup k with
    | some k' => follow al n k'
    | none => k

/-- Through no link a key is itself. -/
theorem follow_zero {κ : Type} [BEq κ] (al : List (κ × κ)) (k : κ) : follow al 0 k = k := rfl

/-- Through n + 1 links a key is the one its first link leads to, taken through n, or itself where it has none. -/
theorem follow_succ {κ : Type} [BEq κ] (al : List (κ × κ)) (n : Nat) (k : κ) :
    follow al (n + 1) k = ((al.lookup k).map (follow al n)).getD k := by
  simp only [follow]; cases al.lookup k <;> rfl

open Verbalization in
/-- The link a subtype atom of two terms, neither a value, says over the subtype pairs sp: its second term is its
first's instance. -/
def linkOfIn (sp : List (Words × Words)) (a : Atom) : Option ((Words × Option Nat) × (Words × Option Nat)) :=
  match subAtomIn sp a, a.ts with
  | some _, [t0, t1] => if t0.val.isNone && t1.val.isNone then some (keyOf a 1 t1, keyOf a 0 t0) else none
  | _, _ => none

open Verbalization in
/-- linkOfIn over the subtype pairs the sentences declare. -/
def linkOf (objs : List Verbalization.Obj) (a : Atom) : Option ((Words × Option Nat) × (Words × Option Nat)) :=
  linkOfIn (subPairs objs) a

open Verbalization in
/-- An atom says a link exactly where it is a subtype atom of two terms, neither a value, the link from its second
term's key to its first's. -/
theorem linkOf_some {objs : List Verbalization.Obj} {a : Atom} {l : (Words × Option Nat) × (Words × Option Nat)} :
    linkOf objs a = some l ↔ ∃ t0 t1, (subAtom objs a).isSome ∧ a.ts = [t0, t1] ∧ t0.val = none ∧
      t1.val = none ∧ l = (keyOf a 1 t1, keyOf a 0 t0) := by
  unfold linkOf linkOfIn
  rw [show subAtomIn (subPairs objs) a = subAtom objs a from rfl]
  constructor
  · intro h
    split at h
    · rename_i _ t0 t1 hs hts
      split at h
      · rename_i hv
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
        exact ⟨t0, t1, by simp [hs], hts, hv.1, hv.2, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · rintro ⟨t0, t1, hs, hts, h0, h1, rfl⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
    simp [hp, hts, h0, h1]

open Verbalization in
/-- The links a rule's subtype atoms say over the subtype pairs sp, in the order the atoms are said. -/
def linksIn (sp : List (Words × Words)) (atoms : List Atom) : List ((Words × Option Nat) × (Words × Option Nat)) :=
  atoms.filterMap (linkOfIn sp)

open Verbalization in
/-- linksIn over the subtype pairs the sentences declare. -/
def links (objs : List Verbalization.Obj) (atoms : List Atom) : List ((Words × Option Nat) × (Words × Option Nat)) :=
  linksIn (subPairs objs) atoms

open Verbalization in
/-- A rule's links are the links its atoms say, in the order the atoms are said. -/
theorem links_eq (objs : List Verbalization.Obj) (atoms : List Atom) :
    links objs atoms = atoms.filterMap (linkOf objs) := rfl

open Verbalization in
/-- A term's variable: its key, taken through the subtype links to the instance it is. -/
def varKey (al : List ((Words × Option Nat) × (Words × Option Nat))) (a : Atom) (j : Nat) (t : Term) :
    Words × Option Nat :=
  follow al al.length (keyOf a j t)

open Verbalization in
/-- A term's variable is its key taken along the links through at most as many as there are. -/
theorem varKey_eq (al : List ((Words × Option Nat) × (Words × Option Nat))) (a : Atom) (j : Nat) (t : Term) :
    varKey al a j t = follow al al.length (keyOf a j t) := rfl

open Verbalization in
/-- The variables of a rule's atoms, in the order they are first said. -/
def keysOf (al : List ((Words × Option Nat) × (Words × Option Nat))) (atoms : List Atom) :
    List (Words × Option Nat) :=
  (atoms.flatMap fun a => (a.ts.zipIdx).filterMap fun tj =>
    if tj.1.val.isSome then none else some (varKey al a tj.2 tj.1)).eraseDups

open Verbalization in
/-- An atom's arguments: a value where the term has one, else the term's variable. -/
def argsOf (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (a : Atom) :
    List Arg :=
  (a.ts.zipIdx).map fun tj => match tj.1.val with
    | some v => .val v
    | none => .var (ks.idxOf (varKey al a tj.2 tj.1))

open Verbalization (Words Atom) in
/-- Each argument of an atom: its term's value where the term has one, and else the variable its key is among the
keys. -/
theorem argsOf_getElem? (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (a : Atom) (j : Nat) :
    (argsOf al ks a)[j]? = a.ts[j]?.map fun t => (t.val.map Arg.val).getD (Arg.var (ks.idxOf (varKey al a j t))) := by
  unfold argsOf
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases a.ts[j]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Nat.zero_add, Option.some.injEq]
    cases t.val <;> rfl

open Verbalization (Words Atom Term) in
/-- Each variable term's key is among its rule's keys. -/
theorem mem_keysOf {al : List ((Words × Option Nat) × (Words × Option Nat))} {atoms : List Atom} {a : Atom} {j : Nat}
    {t : Term} (ha : a ∈ atoms) (ht : a.ts[j]? = some t) (hv : t.val = none) : varKey al a j t ∈ keysOf al atoms := by
  unfold keysOf
  rw [List.mem_eraseDups]
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨a, ha, (t, j), List.mem_zipIdx_iff_getElem?.mpr ht, ?_⟩
  simp [hv]

/-- Two members of a list at the same first place in it are one. -/
theorem idxOf_inj {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have hx' := List.idxOf_lt_length_iff.mpr hx
  have hy' := List.idxOf_lt_length_iff.mpr hy
  have e1 := List.getElem_idxOf hx'
  have e2 := List.getElem_idxOf hy'
  calc x = l[l.idxOf x] := e1.symm
    _ = l[l.idxOf y] := by simp only [h]
    _ = y := e2

open Verbalization (Words Atom Term) in
/-- Two variable terms of a rule's atoms share a variable exactly where their keys, each its noun and subscript, are the
same once taken through the rule's subtype links (varKey): each link takes an atom's second term to its first, and a
term linked to several is taken to the first. -/
theorem argsOf_var {al : List ((Words × Option Nat) × (Words × Option Nat))} {atoms : List Atom} {a a' : Atom}
    {j j' : Nat} {t t' : Term} (ha : a ∈ atoms) (ha' : a' ∈ atoms) (ht : a.ts[j]? = some t)
    (ht' : a'.ts[j']? = some t') (hv : t.val = none) (hv' : t'.val = none) :
    (argsOf al (keysOf al atoms) a)[j]? = (argsOf al (keysOf al atoms) a')[j']? ↔
      varKey al a j t = varKey al a' j' t' := by
  rw [argsOf_getElem?, argsOf_getElem?, ht, ht']
  simp only [Option.map_some, hv, hv', Option.map_none, Option.getD_none, Option.some.injEq, Arg.var.injEq]
  constructor
  · exact idxOf_inj (mem_keysOf ha ht hv) (mem_keysOf ha' ht' hv')
  · intro h
    rw [h]

open Verbalization (Atom Term) in
/-- Where none of a rule's atoms says one instance is another, a term's variable is its key. -/
theorem varKey_links_nil {objs : List Verbalization.Obj} {atoms : List Atom}
    (h : ∀ a ∈ atoms, subAtom objs a = none) (a : Atom) (j : Nat) (t : Term) :
    varKey (links objs atoms) a j t = keyOf a j t := by
  have hl : links objs atoms = [] := by
    unfold links linksIn
    rw [List.filterMap_eq_nil_iff]
    intro a' ha'
    simp only [linkOfIn, show subAtomIn (subPairs objs) a' = subAtom objs a' from rfl, h a' ha']
  rw [hl]
  rfl

open Verbalization in
/-- An atom's fact type and arguments over the subtype pairs sp and the resolver res: its reading's fact type, an
alternate's arguments placed in the primary's order, and where no fact type is declared in it, a subtype atom is its
instance's membership in the more specific noun's population. -/
def atomLegIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (a : Atom) :
    Option (String × List Arg) :=
  match res a.r with
  | some kp => some (kp.1, placed kp.2 (argsOf al ks a))
  | none => (subAtomIn sp a).map fun hn => (typeKey hn.2, (argsOf al ks a).take 1)

open Verbalization in
/-- atomLegIn over the subtype pairs the sentences declare and their resolver. -/
def atomLeg (objs : List Verbalization.Obj) (al : List ((Words × Option Nat) × (Words × Option Nat)))
    (ks : List (Words × Option Nat)) (a : Atom) : Option (String × List Arg) :=
  atomLegIn (subPairs objs) (resolve objs) al ks a

open Verbalization (Words Atom) in
/-- An atom's leg: its reading's fact type, the arguments placed in that fact type's order, and else a subtype atom's
instance in the population of its more specific noun. -/
theorem atomLeg_spec {objs : List Verbalization.Obj} {al : List ((Words × Option Nat) × (Words × Option Nat))}
    {ks : List (Words × Option Nat)} {a : Atom} {ft : String} {args : List Arg} :
    atomLeg objs al ks a = some (ft, args) ↔
      (∃ pq, resolve objs a.r = some (ft, pq) ∧ args = placed pq (argsOf al ks a)) ∨
      (resolve objs a.r = none ∧ ∃ h n, subAtom objs a = some (h, n) ∧ ft = typeKey n ∧
        args = (argsOf al ks a).take 1) := by
  unfold atomLeg atomLegIn
  rw [show subAtomIn (subPairs objs) a = subAtom objs a from rfl]
  rcases hs : resolve objs a.r with _ | ⟨k, pq⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq, false_and, exists_false, false_or, true_and]
    constructor
    · rintro ⟨⟨h, n⟩, hk, rfl, rfl⟩
      exact ⟨h, n, hk, rfl, rfl⟩
    · rintro ⟨h, n, hk, rfl, rfl⟩
      exact ⟨(h, n), hk, rfl, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨pq, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨pq', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-- The comparison a verb says between two roles. -/
def cmpVerb : List String → Option Op
  | ["<"] | ["is", "less", "than"] | ["is", "before"] | ["is", "earlier", "than"]
  | ["is", "fewer", "than"] => some .lt
  | ["<="] | ["is", "at", "most"] | ["is", "less", "than", "or", "equal", "to"] | ["is", "no", "later", "than"]
  | ["is", "no", "more", "than"] => some .le
  | [">"] | ["is", "greater", "than"] | ["is", "more", "than"] | ["exceeds"] | ["is", "after"]
  | ["is", "later", "than"] => some .gt
  | [">="] | ["is", "at", "least"] | ["is", "greater", "than", "or", "equal", "to"] | ["is", "no", "earlier", "than"]
  | ["is", "no", "less", "than"] => some .ge
  | ["="] | ["is", "equal", "to"] => some .eq
  | ["<>"] | ["is", "not", "equal", "to"] => some .ne
  | ["is", "the", "same", "as"] => some .same
  | ["is", "different", "from"] => some .other
  | ["is", "of", "data", "type"] => some .typed
  | ["is", "not", "of", "data", "type"] => some .untyped
  | _ => none

/-- The verbs that say a comparison, each with the comparison it says, and no others. -/
theorem cmpVerb_some {v : List String} {op : Op} :
    cmpVerb v = some op ↔ (v, op) ∈ [
      (["<"], .lt), (["is", "less", "than"], .lt), (["is", "before"], .lt), (["is", "earlier", "than"], .lt),
      (["is", "fewer", "than"], .lt),
      (["<="], .le), (["is", "at", "most"], .le), (["is", "less", "than", "or", "equal", "to"], .le),
      (["is", "no", "later", "than"], .le), (["is", "no", "more", "than"], .le),
      ([">"], .gt), (["is", "greater", "than"], .gt), (["is", "more", "than"], .gt), (["exceeds"], .gt),
      (["is", "after"], .gt), (["is", "later", "than"], .gt),
      ([">="], .ge), (["is", "at", "least"], .ge), (["is", "greater", "than", "or", "equal", "to"], .ge),
      (["is", "no", "earlier", "than"], .ge), (["is", "no", "less", "than"], .ge),
      (["="], .eq), (["is", "equal", "to"], .eq), (["<>"], .ne), (["is", "not", "equal", "to"], .ne),
      (["is", "the", "same", "as"], .same), (["is", "different", "from"], .other),
      (["is", "of", "data", "type"], .typed), (["is", "not", "of", "data", "type"], .untyped)] := by
  constructor
  · intro h
    unfold cmpVerb at h
    split at h <;> first | cases h; decide | cases h
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The comparison that holds exactly where an operator's does not. -/
def Op.not : Op → Op
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq | .same => .other | .other => .same
  | .typed => .untyped | .untyped => .typed

/-- An equality of values is asked by what they count, and one of things by which thing each is. -/
def Op.over (values : Bool) : Op → Op
  | .eq | .same => if values then .eq else .same
  | .ne | .other => if values then .ne else .other
  | op => op

open Verbalization in
/-- An atom that compares two values, where its reading is no fact type the resolver res names and it is no subtype
atom over the subtype pairs sp: `Timestamp1 < Timestamp2`. -/
def cmpAtomIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (a : Atom) : Option Op :=
  match a.r with
  | ⟨_, [(v, [], _)], []⟩ =>
    if (res a.r).isNone && (subAtomIn sp a).isNone && a.ts.length == 2 then cmpVerb v else none
  | _ => none

open Verbalization in
/-- cmpAtomIn over the subtype pairs the sentences declare and their resolver. -/
def cmpAtom (objs : List Verbalization.Obj) (a : Atom) : Option Op := cmpAtomIn (subPairs objs) (resolve objs) a

open Verbalization in
/-- An atom compares two values exactly where its reading, a noun, a verb and a noun, names no fact type, the atom is
no subtype atom and says two terms, and its verb says a comparison. -/
theorem cmpAtom_some {objs : List Verbalization.Obj} {a : Atom} {op : Op} :
    cmpAtom objs a = some op ↔ ∃ h v n, a.r = ⟨h, [(v, [], n)], []⟩ ∧ (resolve objs a.r).isNone ∧
      (subAtom objs a).isNone ∧ a.ts.length = 2 ∧ cmpVerb v = some op := by
  unfold cmpAtom cmpAtomIn
  rw [show subAtomIn (subPairs objs) a = subAtom objs a from rfl]
  split
  · rename_i h v n heq
    have key : ∀ h' v' n', (BReading.mk h [(v, [], n)] [] = BReading.mk h' [(v', [], n')] []) ↔
        h = h' ∧ v = v' ∧ n = n' := by
      intro h' v' n'; simp
    split
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨hr, hs⟩, hl⟩ := c
      constructor
      · intro hv; exact ⟨h, v, n, heq, hr, hs, hl, hv⟩
      · rintro ⟨h', v', n', he, _, _, _, hv⟩
        rw [heq] at he
        obtain ⟨rfl, rfl, rfl⟩ := (key h' v' n').mp he
        exact hv
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at c
      constructor
      · intro hp; cases hp
      · rintro ⟨h', v', n', _, hr, hs, hl, _⟩
        exact absurd hl (c ⟨hr, hs⟩)
  · rename_i hne
    constructor
    · intro hp; cases hp
    · rintro ⟨h', v', n', he, _⟩; exact absurd he (hne h' v' n')

theorem holds_not (op : Op) (x y : String) : holds op.not x y = !holds op x y := by
  cases op
  case same => simp [Op.not, holds, bne]
  case other => simp [Op.not, holds, bne]
  case typed => rfl
  case untyped => simp [Op.not, holds]
  all_goals cases h : compareVal x y <;> simp [Op.not, holds, h]

/-! ### A subtype in its supertype's role

A subtype plays every role of its supertypes (Halpin: subtyping is population inclusion), so an antecedent said in a
reading no fact type is declared in, naming a subtype where a declared reading names one of its ancestors, is that
reading's fact type, with the term at the role it names the subtype at an instance of the subtype: the leg of the
supertype's fact type joined to the leg of instance-of at the subtype. -/

open Verbalization in
/-- The supertypes the pairs give a noun, in the pairs' order. -/
def supersIn (sp : List (Words × Words)) (n : Words) : List Words :=
  sp.filterMap fun p => if p.1 == n then some p.2 else none

open Verbalization in
theorem mem_supersIn {sp : List (Words × Words)} {n a : Words} : a ∈ supersIn sp n ↔ (n, a) ∈ sp := by
  unfold supersIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, hp, h⟩
    by_cases hx : x = n
    · subst hx
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact hp
    · simp [hx] at h
  · intro h
    exact ⟨(n, a), h, by simp⟩

open Verbalization in
/-- The ancestors of the nouns ns through the subtype pairs, nearest first: their supertypes, then those supertypes'
ancestors, through at most k pairs. -/
def ancestorsIn (sp : List (Words × Words)) : Nat → List Words → List Words
  | 0, _ => []
  | k + 1, ns => ns.flatMap (supersIn sp) ++ ancestorsIn sp k (ns.flatMap (supersIn sp))

open Verbalization in
theorem isSubOf_refl (ps : List (Words × Words)) : ∀ (k : Nat) (a : Words), isSubOf ps k a a = true
  | 0, a => by simp [isSubOf]
  | k + 1, a => by simp [isSubOf]

open Verbalization in
/-- Each ancestor of some nouns is a supertype of one of them through as many pairs. -/
theorem mem_ancestorsIn {sp : List (Words × Words)} :
    ∀ {k : Nat} {ns : List Words} {a : Words}, a ∈ ancestorsIn sp k ns → ∃ n ∈ ns, isSubOf sp k n a = true
  | 0, _, _, h => by simp [ancestorsIn] at h
  | k + 1, ns, a, h => by
    rw [ancestorsIn, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨n, hn, ha⟩ := List.mem_flatMap.mp h
      refine ⟨n, hn, ?_⟩
      rw [isSubOf_succ]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inr ⟨(n, a), mem_supersIn.mp ha, rfl, isSubOf_refl sp k a⟩
    · obtain ⟨m, hm, hs⟩ := mem_ancestorsIn h
      obtain ⟨n, hn, hnm⟩ := List.mem_flatMap.mp hm
      refine ⟨n, hn, ?_⟩
      rw [isSubOf_succ]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact Or.inr ⟨(n, m), mem_supersIn.mp hnm, rfl, hs⟩

open Verbalization in
/-- The reading of an instance's membership in an object type: `Object Type Instance is instance of Object Type`. -/
def instOfReading : BReading := ⟨instanceNoun, [(["is", "instance", "of"], [], ["Object", "Type"])], []⟩

open Verbalization in
/-- The reading that says an instance of the noun b is one of its subtype s: `Message is Case`. -/
def isReading (b s : Words) : BReading := ⟨b, [(["is"], [], s)], []⟩

open Verbalization in
/-- The fact type that says a noun's members, over the subtype pairs sp and the resolver res: of its supertypes,
nearest first, the first the readings declare it of, `Message is Case`. -/
def memberFact (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (n : Words) : Option (String × Option (List Nat × List Nat)) :=
  (ancestorsIn sp sp.length [n]).findSome? fun b => res (isReading b n)

open Verbalization in
/-- Whether a noun is a value type's, itself or a subtype of one, over the subtype pairs sp and the value types vt. -/
def valueIn (sp : List (Words × Words)) (vt : Words → Bool) (n : Words) : Bool :=
  vt n || (ancestorsIn sp sp.length [n]).any vt

open Verbalization in
/-- The operator an atom compares by, given the operator its verb says: that of values where a value is compared, and
that of things where both are entities. -/
def opIn (sp : List (Words × Words)) (vt : Words → Bool) (a : Atom) (op : Op) : Op :=
  op.over ((nounsOf a.r).any (valueIn sp vt))

open Verbalization in
/-- A term's membership in a noun's population as a fact the population holds: of a noun whose members the readings say,
that fact type's, the term at both its roles (memberFact); and else a leg of instance-of, the term at its instance and
the noun's name at its object type, of a noun whose instances are filed there. A value type's are not, and every
instance is an Object Type Instance, so of either there is none. -/
def memberLegIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (n : Words) (x : Arg) : Option Leg :=
  match memberFact sp res n with
  | some kp => some { ft := kp.1, args := placed kp.2 [x, x] }
  | none => if valueIn sp vt n || n == instanceNoun then none
    else (res instOfReading).map fun kp => { ft := kp.1, args := placed kp.2 [x, .val (" ".intercalate n)] }

open Verbalization in
theorem memberLegIn_some {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {n : Words} {x : Arg} {e : Leg} :
    memberLegIn sp vt res n x = some e ↔
      (∃ kp, memberFact sp res n = some kp ∧ e = { ft := kp.1, args := placed kp.2 [x, x] }) ∨
      (memberFact sp res n = none ∧ valueIn sp vt n = false ∧ n ≠ instanceNoun ∧ ∃ kp, res instOfReading = some kp ∧
        e = { ft := kp.1, args := placed kp.2 [x, .val (" ".intercalate n)] }) := by
  unfold memberLegIn
  rcases memberFact sp res n with _ | kp
  · by_cases hv : valueIn sp vt n = true
    · simp [hv]
    · by_cases hn : n = instanceNoun
      · simp [hn]
      · simp only [Bool.not_eq_true] at hv
        simp only [hv, Bool.false_or, beq_iff_eq, hn, ite_false, Option.map_eq_some_iff, reduceCtorEq, false_and,
          exists_false, false_or, true_and, ne_eq, not_false_eq_true]
        exact ⟨fun ⟨kp, h, he⟩ => ⟨kp, h, he.symm⟩, fun ⟨kp, h, he⟩ => ⟨kp, h, he.symm⟩⟩
  · simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

open Verbalization in
theorem memberLegIn_said {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {n : Words} {x : Arg} {e : Leg}
    (h : memberLegIn sp vt res n x = some e) : e.neg = false := by
  rcases memberLegIn_some.mp h with ⟨_, -, rfl⟩ | ⟨-, -, -, _, -, rfl⟩ <;> rfl

open Verbalization in
/-- A said atom that says one instance is another, as its instance's membership in the more specific noun's population,
where that is read as facts (memberLegIn). One that holds a term to a value links none, so it gives none. A denied one
gives none: its two terms are linked as one variable, and a denial of
their identity is no fact of either's type. -/
def isLegIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (na : Bool × Atom) : Option Leg :=
  if na.1 || na.2.ts.any (·.val.isSome) then none
  else (subAtomIn sp na.2).bind fun hn => memberLegIn sp vt res hn.2 ((argsOf al ks na.2).headD (.var 0))

open Verbalization in
/-- An antecedent's leg over the subtype pairs sp, the value types vt and the resolver res: said, that one instance is
another, its instance's membership in the more specific noun's population (isLegIn); and else its own (atomLegIn), said
or denied as it is. -/
def anteLegIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (na : Bool × Atom) : Option Leg :=
  (isLegIn sp vt res al ks na).orElse fun _ =>
    (atomLegIn sp res al ks na.2).map fun fa => { ft := fa.1, args := fa.2, neg := na.1 }

open Verbalization in
/-- memberLegIn over the subtype pairs and the value types the sentences declare and their resolver. -/
def memberLeg (objs : List Verbalization.Obj) (n : Words) (x : Arg) : Option Leg :=
  memberLegIn (subPairs objs) (valueNouns objs).contains (resolve objs) n x

open Verbalization in
/-- memberFact over the subtype pairs the sentences declare and their resolver. -/
def saidMembers (objs : List Verbalization.Obj) (n : Words) : Option (String × Option (List Nat × List Nat)) :=
  memberFact (subPairs objs) (resolve objs) n

open Verbalization in
/-- A noun's population is read as facts where the readings say its members, a leg of that fact type, the term at both
its roles; and else exactly where it is no value type's and not Object Type Instance and the sentences declare
instance-of: a said leg of it, the term at its instance and the noun's name at its object type. -/
theorem memberLeg_some {objs : List Verbalization.Obj} {n : Words} {x : Arg} {e : Leg} :
    memberLeg objs n x = some e ↔
      (∃ kp, saidMembers objs n = some kp ∧ e = { ft := kp.1, args := placed kp.2 [x, x] }) ∨
      (saidMembers objs n = none ∧ valueIn (subPairs objs) (valueNouns objs).contains n = false ∧ n ≠ instanceNoun ∧
        ∃ kp, resolve objs instOfReading = some kp ∧
          e = { ft := kp.1, args := placed kp.2 [x, .val (" ".intercalate n)] }) :=
  memberLegIn_some

open Verbalization in
/-- isLegIn over the subtype pairs and the value types the sentences declare and their resolver. -/
def isLeg (objs : List Verbalization.Obj) (al : List ((Words × Option Nat) × (Words × Option Nat)))
    (ks : List (Words × Option Nat)) (na : Bool × Atom) : Option Leg :=
  isLegIn (subPairs objs) (valueNouns objs).contains (resolve objs) al ks na

open Verbalization in
/-- An antecedent is its instance's membership in a population exactly where it is said, a subtype atom, holds no term
to a value, and the more specific noun's population is read as facts. -/
theorem isLeg_some {objs : List Verbalization.Obj} {al : List ((Words × Option Nat) × (Words × Option Nat))}
    {ks : List (Words × Option Nat)} {na : Bool × Atom} {e : Leg} :
    isLeg objs al ks na = some e ↔ na.1 = false ∧ (∀ t ∈ na.2.ts, t.val = none) ∧
      ∃ h n, subAtom objs na.2 = some (h, n) ∧ memberLeg objs n ((argsOf al ks na.2).headD (.var 0)) = some e := by
  unfold isLeg isLegIn
  have hv : (na.2.ts.any (·.val.isSome)) = false ↔ ∀ t ∈ na.2.ts, t.val = none := by
    simp [List.any_eq_false]
  cases hn : na.1
  · cases ha : na.2.ts.any (·.val.isSome)
    · simp only [Bool.or_self, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Prod.exists, true_and,
        iff_true_intro (hv.mp ha)]
      rfl
    · simp only [Bool.or_true, ite_true, reduceCtorEq, true_and, false_iff, not_and]
      intro h
      rw [hv.mpr h] at ha
      cases ha
  · simp

open Verbalization in
/-- anteLegIn over the subtype pairs and the value types the sentences declare and their resolver. -/
def anteLeg (objs : List Verbalization.Obj) (al : List ((Words × Option Nat) × (Words × Option Nat)))
    (ks : List (Words × Option Nat)) (na : Bool × Atom) : Option Leg :=
  anteLegIn (subPairs objs) (valueNouns objs).contains (resolve objs) al ks na

open Verbalization in
/-- An antecedent's leg: its instance's membership in a population, where it says one instance is another (isLeg_some);
or else its leg, said or denied as it is. -/
theorem anteLeg_spec {objs : List Verbalization.Obj} {al : List ((Words × Option Nat) × (Words × Option Nat))}
    {ks : List (Words × Option Nat)} {na : Bool × Atom} {l : Leg} :
    anteLeg objs al ks na = some l ↔ isLeg objs al ks na = some l ∨ (isLeg objs al ks na = none ∧
      ∃ ft args, atomLeg objs al ks na.2 = some (ft, args) ∧ l = { ft := ft, args := args, neg := na.1 }) := by
  unfold anteLeg anteLegIn
  rw [show isLegIn (subPairs objs) (valueNouns objs).contains (resolve objs) al ks na = isLeg objs al ks na from rfl,
    show atomLegIn (subPairs objs) (resolve objs) al ks na.2 = atomLeg objs al ks na.2 from rfl]
  rcases isLeg objs al ks na with _ | e
  · simp only [Option.orElse_none, Option.map_eq_some_iff, Prod.exists, reduceCtorEq, false_or, true_and]
    exact ⟨fun ⟨a, b, h, e⟩ => ⟨a, b, h, e.symm⟩, fun ⟨a, b, h, e⟩ => ⟨a, b, h, e.symm⟩⟩
  · simp

open Verbalization in
/-- The leg of a said antecedent is said. -/
theorem anteLeg_said {objs : List Verbalization.Obj} {al : List ((Words × Option Nat) × (Words × Option Nat))}
    {ks : List (Words × Option Nat)} {a : Atom} {l : Leg} (h : anteLeg objs al ks (false, a) = some l) :
    l.neg = false := by
  rcases anteLeg_spec.mp h with h | ⟨-, _, _, -, rfl⟩
  · obtain ⟨-, -, _, _, -, hm⟩ := isLeg_some.mp h
    exact memberLegIn_said hm
  · rfl

open Verbalization in
/-- A positive identity needs no separate population read when a said
fact binds the very same variable in a role of the more specific noun.
Use reading order for both nouns and arguments, even on an alternate.
Links are computed before this test. A denied leg, the consequent or a
role naming only the supertype cannot witness membership. -/
def witnessedIdentityIn (sp : List (Words × Words))
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (as : List (Bool × Atom)) (na : Bool × Atom) : Bool :=
  match na.1, subAtomIn sp na.2 with
  | false, some (_, n) =>
    match argsOf al ks na.2 with
    | [.var x, .var y] => x == y && as.any fun (neg, a) =>
        !neg && (subAtomIn sp a).isNone && (res a.r).isSome &&
          ((nounsOf a.r).zip (argsOf al ks a)).contains (n, .var x)
    | _ => false
  | _, _ => false

open Verbalization in
/-- A parsed rule as a join over the subtype pairs sp and the resolver res, with whether it is an iff: each atom's
reading must be a fact type res names, a subtype's `is`, or, for an antecedent, a comparison (a denied one its
complement) (anteLegIn). A leg two atoms say is one. A caller that compiles many rules computes sp and res once. -/
def jruleOfIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → Option (Bool × JRule)
  | .drule iff c as =>
    let atoms := c :: as.map (·.2)
    let al := linksIn sp atoms
    let ks := keysOf al atoms
    let cmps := as.filterMap fun na => (cmpAtomIn sp res na.2).map fun op =>
      let args := argsOf al ks na.2
      ({ op := opIn sp vt na.2 (if na.1 then op.not else op)
         a := args.headD (.var 0), b := (args.drop 1).headD (.var 0) } : Comp)
    let rest := as.filter fun na => (cmpAtomIn sp res na.2).isNone && !witnessedIdentityIn sp res al ks as na
    match atomLegIn sp res al ks c, rest.mapM (anteLegIn sp vt res al ks) with
    | some h, some legs =>
      some (iff, { head := h.1, out := h.2, legs := saidFirst legs.eraseDups,
                   cmps := cmps })
    | _, _ => none
  | _ => none

/-- A parsed rule as a join: jruleOfIn over the subtype pairs the sentences declare and their resolver. -/
def jruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → Option (Bool × JRule) :=
  jruleOfIn (subPairs objs) (valueNouns objs).contains (resolve objs)

/-- A rule bound to its variables compiles to the join its atoms say, where each of its atoms says a fact type, is a
subtype atom or, an antecedent, compares two values or, said, names a subtype where a declared reading names one of its
ancestors: whether it is an iff is the sentence's; its head is the consequent's leg (atomLeg); its legs are the
antecedents' apart from comparisons and witnessed identities (anteLeg), each said or denied as the antecedent is, the said ones first; and its
comparisons are the antecedents' that compare values, each between its two terms' arguments, a denied one its
complement (holds_not). Its variables are its keys (keysOf), through its subtype links (links). -/
theorem jruleOf_spec {objs : List Verbalization.Obj} {i : Bool} {c : Verbalization.Atom}
    {as : List (Bool × Verbalization.Atom)} {b : Bool} {r : JRule} :
    jruleOf objs (.drule i c as) = some (b, r) ↔
      b = i ∧ atomLeg objs (links objs (c :: as.map (·.2))) (keysOf (links objs (c :: as.map (·.2)))
        (c :: as.map (·.2))) c = some (r.head, r.out) ∧
      (∃ legs, (as.filter fun na => (cmpAtom objs na.2).isNone &&
          !witnessedIdentityIn (subPairs objs) (resolve objs) (links objs (c :: as.map (·.2)))
            (keysOf (links objs (c :: as.map (·.2))) (c :: as.map (·.2))) as na).mapM
          (anteLeg objs (links objs (c :: as.map (·.2)))
          (keysOf (links objs (c :: as.map (·.2))) (c :: as.map (·.2)))) = some legs ∧
        r.legs = saidFirst legs.eraseDups) ∧
      r.cmps = as.filterMap fun na => (cmpAtom objs na.2).map fun op =>
        let args := argsOf (links objs (c :: as.map (·.2))) (keysOf (links objs (c :: as.map (·.2)))
          (c :: as.map (·.2))) na.2
        ({ op := opIn (subPairs objs) (valueNouns objs).contains na.2 (if na.1 then op.not else op)
           a := args.headD (.var 0), b := (args.drop 1).headD (.var 0) } :
          Comp) := by
  unfold jruleOf jruleOfIn
  simp only [show ∀ atoms, linksIn (subPairs objs) atoms = links objs atoms from fun _ => rfl,
    show ∀ al ks a, atomLegIn (subPairs objs) (resolve objs) al ks a = atomLeg objs al ks a from fun _ _ _ => rfl,
    show ∀ al ks, anteLegIn (subPairs objs) (valueNouns objs).contains (resolve objs) al ks = anteLeg objs al ks from fun _ _ => rfl,
    show ∀ a, cmpAtomIn (subPairs objs) (resolve objs) a = cmpAtom objs a from fun _ => rfl]
  split
  · rename_i hh legss hhead hlegs
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, hhead, ⟨legss, hlegs, rfl⟩, rfl⟩
    · rintro ⟨rfl, hh', ⟨legss', hl', hr⟩, hc⟩
      rw [hhead] at hh'
      rw [hlegs] at hl'
      obtain ⟨rfl⟩ := Option.some.inj hl'
      obtain ⟨hh1, hh2⟩ := Prod.mk.inj (Option.some.inj hh')
      refine ⟨rfl, ?_⟩
      cases r
      simp_all
  · rename_i hn
    simp only [reduceCtorEq, false_iff, not_and]
    rintro _ hh ⟨legss, hl, -⟩ -
    exact hn _ _ hh hl

open Verbalization in
/-- The legs and comparisons of a join subset's atoms, each said or denied, over the subtype pairs sp and the resolver
res, its variables the keys ks through the links al: an atom that compares two values is a comparison between its two
terms' arguments, a denied one its complement (cmpAtomIn), and every other atom is its leg (anteLegIn). -/
def joinPartsIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat)))
    (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (as : List (Bool × Atom)) : Option (List Leg × List Comp) :=
  let cmps := as.filterMap fun na => (cmpAtomIn sp res na.2).map fun op =>
    let args := argsOf al ks na.2
    ({ op := opIn sp vt na.2 (if na.1 then op.not else op), a := args.headD (.var 0),
       b := (args.drop 1).headD (.var 0) } : Comp)
  ((as.filter fun na => (cmpAtomIn sp res na.2).isNone).mapM (anteLegIn sp vt res al ks)).map (·, cmps)

/-- The variables a join's said legs bind, each once, in the order they are first said. -/
def saidOut (legs : List Leg) : List Arg := (vars ((legs.filter (!·.neg)).flatMap (·.args))).eraseDups.map .var

/-- A join subset's two joins, each named nm and reporting the variables its antecedent's said legs bind: the
antecedent's, and the antecedent's joined with the consequent's, so every row of the first is a row of the second
exactly where each binding of the antecedent extends to one of the consequent. -/
def subPair (nm : String) (a c : List Leg × List Comp) : JRule × JRule :=
  let out := saidOut a.1
  ({ head := nm, out := out, legs := saidFirst a.1, cmps := a.2 },
    { head := nm, out := out, legs := saidFirst (a.1 ++ c.1), cmps := a.2 ++ c.2 })

/-- A join subset's name: the fact type of its consequent's first leg. -/
def subName (c : Option (List Leg × List Comp)) : String := ((c.bind (·.1.head?)).map (·.ft)).getD ""

/-- A join subset's pairs of joins, where its antecedent's and its consequent's parts each compile: the subset, and for
an equality its converse too, each row of the consequent's join extended to one of the antecedent's. A consequent that
compares two values says a value comparison, a constraint of its own (Join.comparisonOf), and no subset. -/
def subsOf (nm : String) (iff : Bool) (oa oc : Option (List Leg × List Comp)) : List (JRule × JRule) :=
  match oa, oc with
  | some a, some c => if c.2.isEmpty then subPair nm a c :: if iff then [subPair nm c a] else [] else []
  | _, _ => []

open Verbalization in
/-- A parsed join subset as its pairs of joins over the subtype pairs sp and the resolver res: its consequent's atoms
and its antecedents compile as a bound rule's antecedents do (joinPartsIn), over one set of variables, the keys of all
of its atoms (keysOf) through their subtype links (linksIn). Any other sentence gives none. -/
def jsubOfIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → List (JRule × JRule)
  | .jrule iff cs as =>
    let atoms := cs ++ as.map (·.2)
    let al := linksIn sp atoms
    let ks := keysOf al atoms
    let pc := joinPartsIn sp vt res al ks (cs.map (false, ·))
    subsOf (subName pc) iff (joinPartsIn sp vt res al ks as) pc
  | _ => []

/-- A leg is among a join's legs said first exactly where it is among its legs. -/
theorem mem_saidFirst {l : Leg} {legs : List Leg} : l ∈ saidFirst legs ↔ l ∈ legs := by
  simp only [saidFirst, List.mem_append, List.mem_filter]
  by_cases hn : l.neg = true <;> simp [hn]

theorem mem_subsOf {nm : String} {iff : Bool} {oa oc : Option (List Leg × List Comp)} {s : JRule × JRule}
    (h : s ∈ subsOf nm iff oa oc) : ∃ a c, s = subPair nm a c := by
  cases oa with
  | none => simp [subsOf] at h
  | some a =>
    cases oc with
    | none => simp [subsOf] at h
    | some c =>
      simp only [subsOf] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨a, c, rfl⟩
        · cases iff
          · simp at h
          · exact ⟨c, a, by simpa using h⟩
      · cases h

/-- A join subset's two joins share their name and what they report, the second's legs and comparisons hold the
first's, and each lists its said legs first. -/
theorem subPair_shape (nm : String) (a c : List Leg × List Comp) :
    (subPair nm a c).1.head = (subPair nm a c).2.head ∧ (subPair nm a c).1.out = (subPair nm a c).2.out ∧
      (∀ l ∈ (subPair nm a c).1.legs, l ∈ (subPair nm a c).2.legs) ∧
      (∀ x ∈ (subPair nm a c).1.cmps, x ∈ (subPair nm a c).2.cmps) ∧
      saidFirst (subPair nm a c).1.legs = (subPair nm a c).1.legs ∧
      saidFirst (subPair nm a c).2.legs = (subPair nm a c).2.legs := by
  refine ⟨rfl, rfl, fun l hl => ?_, fun x hx => ?_, saidFirst_saidFirst a.1, saidFirst_saidFirst (a.1 ++ c.1)⟩
  · simp only [subPair, mem_saidFirst, List.mem_append] at hl ⊢
    exact Or.inl hl
  · simp only [subPair, List.mem_append] at hx ⊢
    exact Or.inl hx

open Verbalization in
/-- Each pair of joins a sentence compiles to as a join subset shares its name and what it reports, the second join's
legs and comparisons hold the first's, and each lists its said legs first. -/
theorem jsubOfIn_shape {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))}
    {o : Verbalization.Obj} {s : JRule × JRule} (h : s ∈ jsubOfIn sp vt res o) :
    s.1.head = s.2.head ∧ s.1.out = s.2.out ∧ (∀ l ∈ s.1.legs, l ∈ s.2.legs) ∧ (∀ x ∈ s.1.cmps, x ∈ s.2.cmps) ∧
      saidFirst s.1.legs = s.1.legs ∧ saidFirst s.2.legs = s.2.legs := by
  cases o with
  | jrule iff cs as =>
    simp only [jsubOfIn] at h
    obtain ⟨a, c, rfl⟩ := mem_subsOf h
    exact subPair_shape _ a c
  | _ => simp [jsubOfIn] at h

end Core.Join
