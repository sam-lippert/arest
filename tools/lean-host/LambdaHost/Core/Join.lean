import LambdaHost.Core.JoinCore
import LambdaHost.Verbalization
/-
A PARSED RULE AS A JOIN. Core.JoinCore says what a rule as a join (JRule) means; this module compiles a parsed FORML 2
rule (Verbalization.Obj.drule) into one.

jruleOf compiles a parsed rule: its atoms' readings name the fact types (ftKey, or an alternate reading's primary with
its roles placed), each term's noun and subscript name its variable, and a quoted value is a value. An atom that says
one instance is another ("that Patient is some Person") joins the two terms as one variable and is a leg over the more
specific noun's population: an instance is an instance of its type and of every supertype, and every instance is an
Object Type Instance, so where the two nouns are related by subtyping, or one is Object Type Instance, being both is
being in the more specific one. An object type's population is the leg's fact type, a fact for each instance (typeKey).
An antecedent in a reading no fact type declares, saying a comparison between two roles ("Timestamp1 < Timestamp2", "is
at most", "exceeds"), is a comparison the assignment's values must satisfy, and a denied one is the complement; values
compare as numbers where both are decimal numerals of at most eighteen digits, else as text. The said antecedents are
joined first and the denied ones after, so a denied antecedent reads the terms the said ones bind, and a term only it
names is any value ("it is not true that A has some B").
-/
namespace Core
open Verbalization (BReading)

/-- The declared readings, in the order declared. -/
def declared (objs : List Verbalization.Obj) : List BReading :=
  objs.filterMap fun o =>
    match o with
    | .factType r _ => some r
    | .readings r _ _ => some r
    | _ => none

/-- A declared reading's fact type name: its place among the declared readings. -/
def ftKey (objs : List Verbalization.Obj) (r : BReading) : Option String :=
  ((declared objs).idxOf? r).map fun i => "FT" ++ Nat.repr i

end Core

namespace Core.Join
open Finiteness

/-! ### Alternate readings

A fact type declared "A R B / B S A" says the same roles in each reading, in another order. A fact said in an alternate
names the fact of the primary's order: p takes each of the alternate's positions to the primary's (its noun's role,
where a noun repeats the last not yet taken, as an inverse reading of a ring reverses), and q is its inverse. Both are
checked when they are built (permB, and each position's noun the same in both readings), and then saying a fact in
the alternate and placing it in the primary's order are inverses (alt_fact): the values said in the alternate name
exactly one fact of the fact type, and saying that fact in the alternate gives those values back. -/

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

/-- The alternate's positions in the primary's order, and the inverse, where the two readings' nouns match. -/
def permOf (prim alt : Verbalization.BReading) : Option (List Nat × List Nat) :=
  let n := (nounsOf prim).length
  match assign (nounsOf prim) (nounsOf alt) [] with
  | none => none
  | some p =>
    let q := (List.range n).map p.idxOf
    if permB n p q && (List.range n).all (fun k => (nounsOf alt)[k]? == (p[k]?.bind fun j => (nounsOf prim)[j]?))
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
      exact ((Bool.and_eq_true _ _).mp hc).1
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
/-- A term's variable: its noun and subscript. -/
def keyOf (a : Atom) (j : Nat) (t : Term) : Words × Option Nat := (nounAt a.r j, t.sub)

/-- The declared subtype pairs, (subtype, supertype). -/
def subPairs (objs : List Verbalization.Obj) : List (Verbalization.Words × Verbalization.Words) :=
  objs.filterMap fun o => match o with
    | .subtype a b => some (a, b)
    | _ => none

/-- Whether a is b or one of its subtypes, through at most n declared subtype links. -/
def isSubOf (ps : List (Verbalization.Words × Verbalization.Words)) :
    Nat → Verbalization.Words → Verbalization.Words → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || ps.any fun p => p.1 == a && isSubOf ps n p.2 b

/-- The object type every instance is one of. -/
def instanceNoun : Verbalization.Words := ["Object", "Type", "Instance"]

open Verbalization in
/-- An atom that says an instance is an instance ("that Patient is some Person"): its two nouns' more specific
one, where one is the other or a subtype of it, or the other is the object type every instance is one of. -/
def subAtom (objs : List Verbalization.Obj) (a : Atom) : Option (Words × Words) :=
  match a.r with
  | ⟨h, [(["is"], [], n)], []⟩ =>
    let ps := subPairs objs
    if isSubOf ps ps.length h n || n == instanceNoun then some (h, h)
    else if isSubOf ps ps.length n h || h == instanceNoun then some (h, n)
    else none
  | _ => none

/-- An object type's population, as a fact type: a unary fact for each of its instances. -/
def typeKey (n : Verbalization.Words) : String := "OT " ++ " ".intercalate n

/-- A key taken to the one it is said to be, through at most n links. -/
def follow {κ : Type} [BEq κ] (al : List (κ × κ)) : Nat → κ → κ
  | 0, k => k
  | n + 1, k => match al.lookup k with
    | some k' => follow al n k'
    | none => k

open Verbalization in
/-- The links a rule's subtype atoms say: the second term is the first's instance. -/
def links (objs : List Verbalization.Obj) (atoms : List Atom) : List ((Words × Option Nat) × (Words × Option Nat)) :=
  atoms.filterMap fun a => match subAtom objs a, a.ts with
    | some _, [t0, t1] => if t0.val.isNone && t1.val.isNone then some (keyOf a 1 t1, keyOf a 0 t0) else none
    | _, _ => none

open Verbalization in
/-- A term's variable: its noun and subscript, taken through the subtype links to the instance it is. -/
def varKey (al : List ((Words × Option Nat) × (Words × Option Nat))) (a : Atom) (j : Nat) (t : Term) :
    Words × Option Nat :=
  follow al al.length (keyOf a j t)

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

open Verbalization in
/-- An atom's fact type and arguments: a subtype atom is its instance's membership in the second noun's population;
another is its reading's fact type, an alternate's arguments placed in the primary's order. -/
def atomLeg (objs : List Verbalization.Obj) (al : List ((Words × Option Nat) × (Words × Option Nat)))
    (ks : List (Words × Option Nat)) (a : Atom) : Option (String × List Arg) :=
  match subAtom objs a with
  | some (_, n) => some (typeKey n, (argsOf al ks a).take 1)
  | none => (resolve objs a.r).map fun kp => (kp.1, placed kp.2 (argsOf al ks a))

/-- The comparison a verb says between two roles. -/
def cmpVerb : List String → Option Op
  | ["<"] | ["is", "less", "than"] | ["is", "before"] | ["is", "earlier", "than"] => some .lt
  | ["<="] | ["is", "at", "most"] | ["is", "less", "than", "or", "equal", "to"] | ["is", "no", "later", "than"] =>
    some .le
  | [">"] | ["is", "greater", "than"] | ["exceeds"] | ["is", "after"] | ["is", "later", "than"] => some .gt
  | [">="] | ["is", "at", "least"] | ["is", "greater", "than", "or", "equal", "to"] | ["is", "no", "earlier", "than"] =>
    some .ge
  | _ => none

/-- The comparison that holds exactly where an operator's does not. -/
def Op.not : Op → Op
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

open Verbalization in
/-- An atom that compares two values, where its reading is no declared fact type: "Timestamp1 < Timestamp2". -/
def cmpAtom (objs : List Verbalization.Obj) (a : Atom) : Option Op :=
  match a.r with
  | ⟨_, [(v, [], _)], []⟩ =>
    if (resolve objs a.r).isNone && (subAtom objs a).isNone && a.ts.length == 2 then cmpVerb v else none
  | _ => none

theorem holds_not (op : Op) (x y : String) : holds op.not x y = !holds op x y := by
  cases op <;> cases h : compareVal x y <;> simp [Op.not, holds, h]

open Verbalization in
/-- A parsed rule as a join, with whether it is an iff: each atom's reading must be a declared fact type, a subtype's
"is", or, for an antecedent, a comparison (a denied one its complement). -/
def jruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → Option (Bool × JRule)
  | .drule iff c as =>
    let atoms := c :: as.map (·.2)
    let al := links objs atoms
    let ks := keysOf al atoms
    let cmps := as.filterMap fun na => (cmpAtom objs na.2).map fun op =>
      let args := argsOf al ks na.2
      ({ op := if na.1 then op.not else op, a := args.headD (.var 0), b := (args.drop 1).headD (.var 0) } : Comp)
    let rest := as.filter fun na => (cmpAtom objs na.2).isNone
    match atomLeg objs al ks c, rest.mapM (fun na => (atomLeg objs al ks na.2).map fun fa =>
      ({ ft := fa.1, args := fa.2, neg := na.1 } : Leg)) with
    | some h, some legs =>
      some (iff, { head := h.1, out := h.2, legs := legs.filter (!·.neg) ++ legs.filter (·.neg), cmps := cmps })
    | _, _ => none
  | _ => none

end Core.Join
