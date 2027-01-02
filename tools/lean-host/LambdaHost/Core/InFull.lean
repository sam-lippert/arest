import LambdaHost.Core.Readings
/-
A SENTENCE SAID OF A SUBTYPE, IN FULL. A subtype's instances are instances of its supertypes (Halpin, Information
Modeling and Relational Databases, 2001, Section 6.5), so a sentence may say of a Customer what the readings declare of
a Person. Such a clause is read as the sentence it is short for: `Customer accepts Terms` as `that Customer is that
Person1 and that Person1 accepts Terms`, the clause in the declared reading, over an instance the subtype's is, and that
the one is the other (raiseAtom). A rule says so with the clause among its antecedents or as its consequent, whose fact
is then the supertype's, derived of the subtype's instance (raise). A clause a declared reading reads is as it is said
(raiseAtom_said), and a clause raised is said in a reading that names a fact type, each of its nouns the one the clause
says or one of its supertypes (raisedNouns_spec).

A SUBTYPE'S MEMBERS, SAID. Halpin's subtypes are asserted, derived or semi-derived (Subtyping Revisited, 2007, Section
3): `* Each Entity Type is an Object Type that is of Object Kind 'entity'` says who the entity types are, and
`+ Each Case is a Message that is a first mail` some of the cases. The link between a subtype and its supertype is a
fact type, as NORMA's SubtypeFact is: `Object Type is Entity Type`, a fact for each instance of both, the same instance
at each role. So such a rule derives facts of a fact type as any other does, with that fact type declared for the
subtype it names (memberDecls), and holds beside what a rule derives the instances filed under a semi-derived subtype
and those of its own subtypes with members said (memberRules).
-/
namespace Core.InFull
open Verbalization (BReading Words Atom Term)
open Join

/-- The combinations of each noun, or one of its ancestors through the subtype pairs sp, at its role: each noun itself
first, then its ancestors nearest first, and last Object Type Instance, which every instance is. -/
def raisings (sp : List (Words × Words)) : List Words → List (List Words)
  | [] => [[]]
  | n :: ns => (n :: (ancestorsIn sp sp.length [n] ++ [instanceNoun]).eraseDups).flatMap fun a => (raisings sp ns).map (a :: ·)

/-- A reading with the nouns ns at its roles. -/
def withNouns (r : BReading) (ns : List Words) : BReading :=
  { r with head := ns.headD [], mids := (r.mids.zip (ns.drop 1)).map fun mn => (mn.1.1, mn.1.2.1, mn.2) }

/-- The nouns a reading that names no fact type is raised to: the first combination of its nouns and their ancestors
whose reading names one. -/
def raisedNouns (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (r : BReading) : Option (List Words) :=
  if (res r).isSome then none else (raisings sp (nounsOf r)).find? fun ns => (res (withNouns r ns)).isSome

theorem mem_raisings {sp : List (Words × Words)} :
    ∀ {ns ms : List Words}, ms ∈ raisings sp ns →
      ms.length = ns.length ∧ ∀ (j : Nat) (n m : Words), ns[j]? = some n → ms[j]? = some m →
        isSubOf sp sp.length n m = true ∨ m = instanceNoun
  | [], ms, h => by
    rw [raisings, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun j n m h => by simp at h⟩
  | n :: ns, ms, h => by
    rw [raisings] at h
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨ms', hms, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl, hs⟩ := mem_raisings hms
    refine ⟨by simp [hl], fun j n' m' hn hm' => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn hm'
      subst hn hm'
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (isSubOf_refl _ _ _)
      · rcases List.mem_append.mp (List.mem_eraseDups.mp ha) with ha | ha
        · obtain ⟨b, hb, hab⟩ := mem_ancestorsIn ha
          rw [List.mem_singleton] at hb
          exact Or.inl (hb ▸ hab)
        · exact Or.inr (List.mem_singleton.mp ha)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hn hm'
      exact hs j n' m' hn hm'

/-- A reading that names no fact type is raised only to one that does, each noun the reading's own at that role, a
supertype of it or the object type that every instance is one of. -/
theorem raisedNouns_spec {sp : List (Words × Words)} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {r : BReading} {ns : List Words} (h : raisedNouns sp res r = some ns) :
    res r = none ∧ (res (withNouns r ns)).isSome = true ∧ ns.length = (nounsOf r).length ∧
      ∀ (j : Nat) (n m : Words), (nounsOf r)[j]? = some n → ns[j]? = some m →
        isSubOf sp sp.length n m = true ∨ m = instanceNoun := by
  unfold raisedNouns at h
  split at h
  · cases h
  · rename_i hr
    exact ⟨by simpa using hr, by simpa using List.find?_some h, mem_raisings (List.mem_of_find?_eq_some h)⟩

/-- That the instance the noun n says with the subscript i is the one the noun m says with the subscript k. -/
def sameAs (n : Words) (i : Option Nat) (m : Words) (k : Nat) : Atom :=
  ⟨isReading n m, [{ q := .that, sub := i }, { q := .that, sub := some k }]⟩

/-- The roles of a clause raised to the nouns ns that change their noun and say a variable: each with its noun, its
subscript, the noun it is raised to and a subscript of its own, counted from k. -/
def changed (a : Atom) (ns : List Words) (k : Nat) : List (Nat × Words × Option Nat × Words × Nat) :=
  (List.range a.ts.length).filterMap fun j =>
    match a.ts[j]? with
    | some t => if t.val.isSome || nounAt a.r j == ns.getD j [] then none
      else some (j, nounAt a.r j, t.sub, ns.getD j [], k + j)
    | none => none

/-- A clause raised to the nouns ns: its reading with them at its roles, each role that changes its noun saying a
variable of its own; and that each such variable is the one the clause says. -/
def raiseTo (a : Atom) (ns : List Words) (k : Nat) : Atom × List Atom :=
  let cs := changed a ns k
  (⟨withNouns a.r ns, a.ts.mapIdx fun j t => match cs.lookup j with
      | some (_, _, _, k') => { t with sub := some k' }
      | none => t⟩,
    cs.map fun c => sameAs c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)

/-- Whether a clause says a variable, by its noun and subscript, at a role. -/
def saysVar (n : Words) (i : Option Nat) (a : Atom) : Bool :=
  (List.range a.ts.length).any fun j =>
    nounAt a.r j == n && (a.ts[j]?.any fun t => t.sub == i && t.val.isNone && t.q != .no)

/-- What each entity type with a reference mode of one part is identified by: `Customer(.Email Address) is an entity
type.` says a Customer has an Email Address, one of its own (Halpin 2001, Section 3.4). -/
def refsOf (objs : List Verbalization.Obj) : List (Words × Words) :=
  objs.filterMap fun o => match o with
    | .entityType n m =>
      let v := ((m.splitOn " ").filter (!·.isEmpty)).map undot
      if (refParts m).isEmpty && v.any (!·.isEmpty) then some (n, v) else none
    | _ => none

/-- The entity types that a value type identifies: whose reference mode it is. -/
def identifies (refs : List (Words × Words)) (v : Words) : List Words :=
  refs.filterMap fun (e, w) => if w == v then some e else none

/-- That an instance is what its reference mode says, `Customer has Email Address`, where no fact type is declared in
that reading: that it is identified by that value, its own mode's or that of one of its supertypes. -/
def identifiedBy (sp refs : List (Words × Words)) (a : Atom) : Option Atom :=
  match a.r with
  | ⟨e, [(["has"], [], v)], []⟩ =>
    if (e :: ancestorsIn sp sp.length [e]).any fun b => refs.contains (b, v) then
      some { a with r := ⟨e, [(["is", "identified", "by"], [], v)], []⟩ }
    else none
  | _ => none

/-- That an instance of one type is one of another, neither a supertype of the other but both subtypes of a third,
`that Request is some Mail`: that it is an instance of the third, `that Request is that Message1`, which is one of the
other, `that Message1 is some Mail`. -/
def siblings (sp : List (Words × Words)) (k : Nat) (a : Atom) : Option (Atom × Atom) :=
  match a.r, a.ts with
  | ⟨h, [(["is"], [], n)], []⟩, [t0, t1] =>
    if t0.val.isSome || t1.val.isSome then none
    else ((ancestorsIn sp sp.length [h]).find? fun c => isSubOf sp sp.length n c).map fun c =>
      (sameAs h t0.sub c k, ⟨isReading c n, [{ q := .that, sub := some k }, t1]⟩)
  | _, _ => none

/-- A clause as it is read: itself where its reading names a fact type, or says one instance is another or a
comparison, or where nothing below reads it; that an instance is identified by a value, where it says its reference
mode; that an instance is one of a third type and that one of the other, where it says it is one of a sibling; and else
raised, a denied one only where each instance it changes is said by another clause the rule holds of it, so that what
it denies is said of that instance. -/
def raiseAtom (sp refs : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (others : List Atom) (k : Nat) (na : Bool × Atom) : Atom × List Atom :=
  if (res na.2.r).isSome || (subAtomIn sp na.2).isSome || na.2.ts.any (·.q == .no) then (na.2, []) else
  match identifiedBy sp refs na.2, if na.1 then none else siblings sp k na.2, raisedNouns sp res na.2.r with
  | some a, _, _ => (a, [])
  | none, some (a, b), _ => (a, [b])
  | none, none, some ns =>
    if na.1 && !(changed na.2 ns k).all (fun c => others.any (saysVar c.2.1 c.2.2.1)) then (na.2, [])
    else raiseTo na.2 ns k
  | none, none, none => (na.2, [])

/-- A clause whose reading names a fact type is as it is said. -/
theorem raiseAtom_said {sp refs : List (Words × Words)}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {others : List Atom} {k : Nat}
    {na : Bool × Atom} (h : (res na.2.r).isSome = true) : raiseAtom sp refs res others k na = (na.2, []) := by
  simp [raiseAtom, h]

/-- A clause read otherwise than it is said says what an instance is identified by, or that it is one of a sibling
type, or is said in a reading that names a fact type, each noun the clause's own or a supertype of it, with clauses
beside it that say only that one instance is another. -/
theorem raiseAtom_spec {sp refs : List (Words × Words)}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {others : List Atom} {k : Nat}
    {na : Bool × Atom} :
    raiseAtom sp refs res others k na = (na.2, []) ∨
      (∃ a, identifiedBy sp refs na.2 = some a ∧ raiseAtom sp refs res others k na = (a, [])) ∨
      (∃ a b, siblings sp k na.2 = some (a, b) ∧ raiseAtom sp refs res others k na = (a, [b])) ∨
      ∃ ns, raisedNouns sp res na.2.r = some ns ∧ raiseAtom sp refs res others k na = raiseTo na.2 ns k ∧
        (raiseTo na.2 ns k).1.r = withNouns na.2.r ns ∧
        ∀ i ∈ (raiseTo na.2 ns k).2, ∃ n s m k', i = sameAs n s m k' := by
  unfold raiseAtom
  split
  · exact Or.inl rfl
  · rcases identifiedBy sp refs na.2 with _ | a
    · rcases hs : (if na.1 then none else siblings sp k na.2) with _ | ⟨a, b⟩
      · rcases hn : raisedNouns sp res na.2.r with _ | ns
        · exact Or.inl rfl
        · dsimp only
          split
          · exact Or.inl rfl
          · refine Or.inr (Or.inr (Or.inr ⟨ns, rfl, rfl, rfl, fun i hi => ?_⟩))
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp hi
            exact ⟨_, _, _, _, rfl⟩
      · refine Or.inr (Or.inr (Or.inl ⟨a, b, ?_, rfl⟩))
        split at hs
        · cases hs
        · exact hs
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)

/-- The clauses raised, each with subscripts of its own from k on, m apart. -/
def raiseAll (sp refs : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (said : List Atom) (k m : Nat) (as : List (Bool × Atom)) : List (Bool × Atom) :=
  as.zipIdx.flatMap fun nai =>
    let p := raiseAtom sp refs res said (k + nai.2 * m) nai.1
    (nai.1.1, p.1) :: p.2.map ((false, ·))

/-- What a clause in a declared reading that says an instance of one type is one of another says of the two: that they
are one instance. `Order is Parcel`, declared a fact type of two types neither a supertype of the other, holds of each
order that is a parcel the one instance at both its roles, so a rule that says it of an order says which parcel it is
of. -/
def saysSame (sp : List (Words × Words)) (a : Atom) : Option Atom :=
  match a.r, a.ts with
  | ⟨h, [(["is"], [], n)], []⟩, [t0, t1] =>
    if (subAtomIn sp a).isSome || t0.val.isSome || t1.val.isSome || t0.q == .no then none
    else some ⟨⟨h, [(["is", "identified", "by"], [], n)], []⟩, [{ t0 with q := .that }, { t1 with q := .that }]⟩
  | _, _ => none

/-- The antecedents a rule says beside its own: of each of its said clauses in a declared reading that says two types'
instances are one, that they are (saysSame). -/
def sames (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (as : List Atom) : List (Bool × Atom) :=
  (as.filterMap fun a => if (res a.r).isSome then saysSame sp a else none).map ((false, ·))

/-- A subscript over every one the atoms say, and a step over every number of roles they have. -/
def above (atoms : List Atom) : Nat × Nat :=
  ((atoms.flatMap fun a => a.ts.filterMap (·.sub)).foldl max 0 + 1, (atoms.map (·.ts.length)).foldl max 0 + 1)

/-- A rule or a test over roles, its variables bound, with each clause said of a subtype read in full (raiseAtom): what
a consequent says of a subtype's instance it says of the supertype's, which the antecedents then say it is. Any other
sentence is as it is said. -/
def raiseBound (sp refs : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → Verbalization.Obj
  | .drule i c as =>
    let km := above (c :: as.map (·.2))
    let said := (as.filter (!·.1)).map (·.2)
    let c' := raiseAtom sp refs res said (km.1 + as.length * km.2) (false, c)
    .drule i c'.1 (raiseAll sp refs res said km.1 km.2 as ++ c'.2.map ((false, ·)) ++ sames sp res (c :: said))
  | .agg i c v f x as =>
    let km := above (c :: as.map (·.2))
    let said := (as.filter (!·.1)).map (·.2)
    let c' := raiseAtom sp refs res said (km.1 + as.length * km.2) (false, c)
    .agg i c'.1 v f x (raiseAll sp refs res said km.1 km.2 as ++ c'.2.map ((false, ·)) ++ sames sp res (c :: said))
  | .jrule i cs as =>
    let km := above (cs ++ as.map (·.2))
    .jrule i cs (raiseAll sp refs res ((as.filter (!·.1)).map (·.2)) km.1 km.2 as)
  | .impossible d as =>
    let km := above as
    .impossible d ((raiseAll sp refs res as km.1 km.2 (as.map ((false, ·)))).map (·.2))
  | .deontic d o => .deontic d (raiseBound sp refs res o)
  | o => o

/-- A sentence with each clause read in full: a rule over bare nouns as the rule bound to its variables it says
(boundOf), where a clause of it is read otherwise than it is said, and else as it is. -/
def raise (sp refs : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (o : Verbalization.Obj) : Verbalization.Obj :=
  let b := boundOf o
  let r := raiseBound sp refs res b
  if r = b then o else r

theorem raiseAll_said {sp refs : List (Words × Words)} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {said : List Atom} {k m : Nat} {as : List (Bool × Atom)} (h : ∀ na ∈ as, (res na.2.r).isSome = true) :
    raiseAll sp refs res said k m as = as := by
  have key : ∀ (n : Nat) (as : List (Bool × Atom)), (∀ na ∈ as, (res na.2.r).isSome = true) →
      ((as.zipIdx n).flatMap fun nai =>
        (nai.1.1, (raiseAtom sp refs res said (k + nai.2 * m) nai.1).1) ::
          (raiseAtom sp refs res said (k + nai.2 * m) nai.1).2.map ((false, ·))) = as := by
    intro n as
    induction as generalizing n with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      rw [List.zipIdx_cons, List.flatMap_cons, raiseAtom_said (h a List.mem_cons_self),
        ih (n + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)]
      rfl
  exact key 0 as h

/-- A rule each of whose clauses is said in a declared reading, none that two types' instances are one, is as it is
said. -/
theorem raise_said {sp refs : List (Words × Words)}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {i : Bool} {c : Atom} {as : List (Bool × Atom)}
    (hc : (res c.r).isSome = true) (h : ∀ na ∈ as, (res na.2.r).isSome = true)
    (hs : ∀ a ∈ c :: as.map (·.2), saysSame sp a = none) : raise sp refs res (.drule i c as) = .drule i c as := by
  have hn : sames sp res (c :: (as.filter (!·.1)).map (·.2)) = [] := by
    simp only [sames, List.map_eq_nil_iff, List.filterMap_eq_nil_iff]
    intro a ha
    split
    · refine hs a ?_
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · obtain ⟨na, hna, rfl⟩ := List.mem_map.mp ha
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mp hna).1)
    · rfl
  have hb : raiseBound sp refs res (.drule i c as) = .drule i c as := by
    simp only [raiseBound]
    rw [raiseAtom_said (na := (false, c)) hc, raiseAll_said h, hn]
    simp
  simp [raise, boundOf, hb]

/-! ### A subtype's members, said -/

/-- A subtype whose members a rule says: the subtype, the supertype its first rule draws them from, and whether its
rules say only some of them, those filed under it members besides. -/
structure Said where
  sub : Words
  sup : Words
  some : Bool
deriving DecidableEq

/-- The subtypes whose members the definitions ds say, each once, the supertype its first definition names, and
semi-derived where one of its definitions is; and each other supertype of one of them that is no supertype of what it is
drawn from, whose members its members are besides those filed under it. -/
def saidOf (sp : List (Words × Words)) (ds : List Said) : List Said :=
  let subs := (ds.map (·.sub)).eraseDups.filterMap fun s =>
    (ds.find? (·.sub == s)).map fun d => { d with some := ds.any fun e => e.sub == s && e.some }
  let over := subs.flatMap fun d => ((ancestorsIn sp sp.length [d.sub]).filter fun a =>
    !isSubOf sp sp.length d.sup a && !subs.any (·.sub == a)).map fun a => (⟨a, d.sup, true⟩ : Said)
  subs ++ ((over.map (·.sub)).eraseDups.filterMap fun a => over.find? (·.sub == a))

/-- A definition's clauses, put apart as a rule's are: an "and" before "that" or before a denial opens a clause, and
"and that" before a predicate says it of the supertype: `and that owns some Car` of a Person as `and that Person owns
some Car`. A noun opens with a capital, and a predicate does not. -/
def goingOn (b : Words) : List Verbalization.Tok → List Verbalization.Tok
  | .word "and" :: .kw .that :: .word w :: rest =>
    .kw .andKw :: .kw .that :: (if (w.toList.head?.map Char.isLower).getD false then Verbalization.ws b else []) ++
      .word w :: goingOn b rest
  | .word "and" :: .kw .notTrue :: rest => .kw .andKw :: .kw .notTrue :: goingOn b rest
  | t :: rest => t :: goingOn b rest
  | [] => []

/-- Clauses that no "and" puts apart are as they are said. -/
theorem goingOn_one (b : Words) : ∀ {p : List Verbalization.Tok}, .word "and" ∉ p → goingOn b p = p
  | [], _ => by simp [goingOn]
  | t :: rest, h => by
    have ht : t ≠ .word "and" := fun e => h (e ▸ List.mem_cons_self)
    have hr := goingOn_one b (p := rest) fun hm => h (List.mem_cons_of_mem _ hm)
    unfold goingOn
    split
    · rename_i e
      exact absurd (List.cons.inj e).1 ht
    · rename_i e
      exact absurd (List.cons.inj e).1 ht
    · rename_i e
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      rw [hr]
    · rename_i e
      cases e

/-- The rule a subtype's definition says: `* Each Case is a Message that is a first mail` says `Message is Case if that
Message is a first mail`. A sentence that opens with "Each" says "some" as a quantifier, a rule as what binds its noun
(Verbalization.someOf). -/
def definedRule (ts : List Verbalization.Tok) : Option (List Verbalization.Tok) :=
  (Verbalization.definedSubtype ts).map fun (a, b, p) =>
    Verbalization.ws (b ++ "is" :: a) ++ .kw .ifKw :: .kw .that :: Verbalization.ws b ++
      (goingOn b p).map Verbalization.someOf

/-- `Each A is a B that P` says `B is A if that B P`, where A says no "is". -/
theorem definedRule_eq (a b : Words) (art : String) (p : List Verbalization.Tok) (ha : "is" ∉ a)
    (hart : art = "a" ∨ art = "an") (ha0 : a ≠ []) (hb0 : b ≠ []) :
    definedRule (.kw .each :: Verbalization.ws (a ++ "is" :: art :: b) ++ .kw .that :: p) =
      some (Verbalization.ws (b ++ "is" :: a) ++ .kw .ifKw :: .kw .that :: Verbalization.ws b ++
        (goingOn b p).map Verbalization.someOf) := by
  unfold definedRule
  rw [Verbalization.definedSubtype_eq a b art p ha hart ha0 hb0]
  rfl

/-- The rule that an instance filed under a subtype is one of its members: `Message is Case if that Message is that
Object Type Instance and that Object Type Instance is instance of Object Type 'Case'`. -/
def filedRule (d : Said) : Verbalization.Obj :=
  .drule false ⟨isReading d.sup d.sub, [{}, {}]⟩
    [(false, ⟨isReading d.sup instanceNoun, [{ q := .that }, { q := .that }]⟩),
     (false, ⟨instOfReading, [{ q := .that }, { val := some (" ".intercalate d.sub) }]⟩)]

/-- The rule that a member of a subtype is one of its supertype's: `Message is Request if that Message is some Case`. -/
def upRule (d : Said) (s : Words) : Verbalization.Obj :=
  .drule false ⟨isReading d.sup d.sub, [{}, {}]⟩ [(false, ⟨isReading d.sup s, [{ q := .that }, { q := .some }]⟩)]

/-- Whether the definitions draw every member of a subtype from another, or from one below it: `* Each Open Case is a Case
that is unanswered`. Who is an Open Case is a Case before the rule applies, so its members make no Case, and a rule that
said so would lead a Case back to what is said of it. -/
def drawnFrom (sp : List (Words × Words)) (ds : List Said) (e s : Words) : Bool :=
  ds.all fun d => d.sub != e || !d.some && (d.sup == s || isSubOf sp sp.length d.sup s)

/-- What the subtypes with members said add to the sentences: each one's fact type, declared derived, and, of one whose
rules say only some of its members, the rules that those filed under it are, and the members of its subtypes with
members said, but for a subtype whose members are drawn from it. -/
def memberObjs (sp : List (Words × Words)) (ds : List Said) : List Verbalization.Obj :=
  let ss := saidOf sp ds
  ss.map (fun d => .factType (isReading d.sup d.sub) true) ++
    (ss.filter (·.some)).flatMap fun d => filedRule d ::
      (ss.filter fun e => e.sub != d.sub && isSubOf sp sp.length e.sub d.sub && !drawnFrom sp ds e.sub d.sub).map fun e =>
        upRule d e.sub

/-- What is added is each such subtype's fact type, its filed instances' rule and its subtypes' rules, and nothing
else. -/
theorem mem_memberObjs {sp : List (Words × Words)} {ds : List Said} {o : Verbalization.Obj} :
    o ∈ memberObjs sp ds ↔ ∃ d ∈ saidOf sp ds, o = .factType (isReading d.sup d.sub) true ∨
      (d.some = true ∧ (o = filedRule d ∨ ∃ e ∈ saidOf sp ds, (e.sub ≠ d.sub ∧
        isSubOf sp sp.length e.sub d.sub = true) ∧ drawnFrom sp ds e.sub d.sub = false ∧ o = upRule d e.sub)) := by
  simp only [memberObjs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_cons,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨d, ⟨hd, hs⟩, rfl | ⟨e, ⟨he, hn, hsub⟩, rfl⟩⟩)
    · exact ⟨d, hd, Or.inl rfl⟩
    · exact ⟨d, hd, Or.inr ⟨hs, Or.inl rfl⟩⟩
    · exact ⟨d, hd, Or.inr ⟨hs, Or.inr ⟨e, he, hn, hsub, rfl⟩⟩⟩
  · rintro ⟨d, hd, rfl | ⟨hs, rfl | ⟨e, he, hn, hsub, rfl⟩⟩⟩
    · exact Or.inl ⟨d, hd, rfl⟩
    · exact Or.inr ⟨d, ⟨hd, hs⟩, Or.inl rfl⟩
    · exact Or.inr ⟨d, ⟨hd, hs⟩, Or.inr ⟨e, ⟨he, hn, hsub⟩, rfl⟩⟩

/-- Every subtype a definition says members of has its fact type among them. -/
theorem memberObjs_declares {sp : List (Words × Words)} {ds : List Said} {d : Said} (h : d ∈ ds) :
    ∃ b, Verbalization.Obj.factType (isReading b d.sub) true ∈ memberObjs sp ds := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨d, h, by simp⟩ : (ds.find? (·.sub == d.sub)).isSome)
  have hs : e.sub = d.sub := by simpa using List.find?_some he
  refine ⟨e.sup, mem_memberObjs.mpr ⟨{ e with some := ds.any fun e' => e'.sub == d.sub && e'.some }, ?_, Or.inl ?_⟩⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨d.sub, List.mem_eraseDups.mpr (List.mem_map_of_mem h), by rw [he]; rfl⟩)
  · simp [hs]

end Core.InFull
