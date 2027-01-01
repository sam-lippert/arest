import LambdaHost.Core.InFull
/-
A CONSTRAINT SAID OF A SUBTYPE ABOUT WHAT ITS SUPERTYPE DOES. A subtype inherits the roles of its supertypes (Halpin,
Information Modeling and Relational Databases, 2001, Section 6.5), so `Each Tutor has some Age` says of the tutors what
`Person has Age` declares of every person. No role of the fact type is the subtype's own, so no column and no key says
such a constraint: it is a test of the facts there are.

A uniqueness says that no two facts agree at the roles it spans and differ at the other; an exclusion, that no two of its
clauses hold of one object; each is what Halpin reads it as in the negative, `It is impossible that ...`. A mandatory,
and an inclusive-or, says that whoever is in the subtype plays one of the roles: a join subset, whose antecedent is that
it is one. A ring constraint says that two or three facts are not there together, or that one follows from others. So
each is read as the sentence it is equivalent to (restated), whose clauses are then read in full (InFull.raise), and a
constraint each of whose clauses a declared reading reads is as it is said (restated_known).

A CLAUSE THAT SAYS WHAT AN INSTANCE IS. `that Person is a Tutor` is `that Person is some Tutor` (typed). A RULE WHOSE ONLY
CONDITION IS A DENIAL, `If some Resource is not free then that Resource is allocated to some Cost Object`, says that each
resource is allocated or free (oneOrOther).

A FACT SAID OF A SUBTYPE. `Cat 'Tom' is tame` says what `Animal is tame` declares, and that Tom is a cat (members).
-/
namespace Core.Subjects
open Verbalization (BReading Words Atom Term)
open Join InFull

abbrev Resolve := BReading → Option (String × Option (List Nat × List Nat))

/-! ### A clause that says what an instance is -/

/-- Whether a reading says a declared fact type, of its nouns or of supertypes of them. -/
def says (sp : List (Words × Words)) (res : Resolve) (r : BReading) : Bool :=
  (res r).isSome || (raisedNouns sp res r).isSome

/-- That the instance a term says is one of the type n: that the one is the other, and where it is denied the fact that
it is, in the reading that says the members of n, and else in instance-of. -/
def isOne (res : Resolve) (neg : Bool) (h : Words) (t : Term) (n : Words) : Atom :=
  if !neg || (res (isReading h n)).isSome then ⟨isReading h n, [t, { q := if neg then .that else .some }]⟩
  else ⟨⟨h, [(["is", "instance", "of"], [], ["Object", "Type"])], []⟩, [t, { val := some (" ".intercalate n) }]⟩

/-- A clause of a rule that no declared reading reads and that says an instance is a member of a subtype, `that Person is
a Tutor`, as that it is one. -/
def typed (sp : List (Words × Words)) (res : Resolve) (na : Bool × Atom) : Bool × Atom :=
  match na.2.r, na.2.ts with
  | ⟨h, [], c⟩, [t] =>
    if says sp res na.2.r then na else ((subtypeSaid sp h c).map fun n => (na.1, isOne res na.1 h t n)).getD na
  | _, _ => na

/-- A clause in a declared reading is as it is said. -/
theorem typed_said {sp : List (Words × Words)} {res : Resolve} {na : Bool × Atom} (h : (res na.2.r).isSome = true) :
    typed sp res na = na := by
  unfold typed
  split
  · simp [says, h]
  · rfl

/-- The sentence that each object of a type is one or the other, where a rule says that whoever is not the other is the
one, and the one is no fact type that rules give. -/
def oneOrOther (filled : BReading → Bool) : Verbalization.Obj → Option Verbalization.Obj
  | .drule false c [(true, u)] =>
    let each := fun (a : Atom) => { a with ts := a.ts.mapIdx fun j t => if j == 0 then {} else { t with q := .some, sub := none } }
    if filled c.r || c.r.head != u.r.head || (c.ts.headD {}).sub != (u.ts.headD {}).sub ||
      ([c, u].any fun a => a.ts.any (·.val.isSome)) then none else some (.disj true c.r.head [each c, each u])
  | _ => none

/-- A sentence with each of its clauses that says what an instance is as the one that says it in full. -/
def clauses (sp : List (Words × Words)) (res : Resolve) (filled : BReading → Bool) :
    Verbalization.Obj → Verbalization.Obj
  | .drule i c as => let o := .drule i c (as.map (typed sp res)); (oneOrOther filled o).getD o
  | .jrule i cs as => .jrule i cs (as.map (typed sp res))
  | .agg i c v f x as => .agg i c v f x (as.map (typed sp res))
  | .impossible d as => .impossible d (as.map fun a => (typed sp res (false, a)).2)
  | .deontic d o => .deontic d (clauses sp res filled o)
  | o => o

/-! ### A fact said of a subtype -/

/-- Who a fact says its players are, beyond what the roles of its fact type say: each value of a role whose player the
speaker names by a type below the declared one, with that type, where such a type's instances are filed. -/
def members (filed : Nat → Words → Bool) (declared named : List Words) (vs : List String) : List (String × Words) :=
  if named == declared then [] else
  ((declared.zip named).zip vs).zipIdx.filterMap fun (((d, n), v), i) =>
    if n != d && filed i n then some (v, n) else none

/-- A fact said of the declared players says no more of who they are. -/
theorem members_declared (filed : Nat → Words → Bool) (d : List Words) (vs : List String) :
    members filed d d vs = [] := by simp [members]

/-- Each is a value of the fact with the type that the speaker names it by, which its role does not say. -/
theorem members_said {filed : Nat → Words → Bool} {d ns : List Words} {vs : List String} {v : String} {n : Words}
    (h : (v, n) ∈ members filed d ns vs) :
    ∃ i, vs[i]? = some v ∧ ns[i]? = some n ∧ d[i]? ≠ some n ∧ filed i n = true := by
  unfold members at h
  split at h
  · cases h
  · obtain ⟨⟨⟨⟨e, m⟩, w⟩, i⟩, hm, hs⟩ := List.mem_filterMap.mp h
    have hi := List.mem_zipIdx_iff_getElem?.mp hm
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp h1
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨hc, e⟩ := hs
    cases e
    exact ⟨i, h2, h4, by rw [h3]; exact fun e => hc.1 (Option.some.inj e).symm, hc.2⟩

/-! ### A constraint said of a subtype -/

/-- A term that says the object a constraint is about: bare or "that", and no value. -/
def about (t : Term) : Bool := (t.q == .that || t.q == .bare) && t.val.isNone

/-- A clause with the roles in ks the constraint's own and a variable of its own, counted from s, at every other. -/
def own (ks : List Nat) (s : Nat) (a : Atom) : Atom :=
  { a with ts := a.ts.mapIdx fun j t => if ks.contains j then { q := .that, sub := t.sub }
      else if t.val.isSome then { val := t.val } else { q := .some, sub := some (s + j) } }

/-- That two instances of a type are not one. -/
def differ (n : Words) (i j : Nat) : Atom :=
  ⟨⟨n, [(["is", "different", "from"], [], n)], []⟩, [{ q := .that, sub := some i }, { q := .that, sub := some j }]⟩

/-- A constraint over clauses of one object: how many of them hold, the object's type, and each clause with its role
that says the object. -/
structure Said where
  holds : Verbalization.Holds
  x : Words
  as : List (Nat × Atom)

/-- A clause of the object x said in words: a unary fact type, or a subtype it is a member of. -/
def worded (sp : List (Words × Words)) (res : Resolve) (x c : Words) : Atom :=
  match if says sp res ⟨x, [], c⟩ then none else subtypeSaid sp x c with
  | some n => ⟨isReading x n, [{ q := .that }, { q := .some }]⟩
  | none => ⟨⟨x, [], c⟩, [{ q := .that }]⟩

/-- The constraint over clauses of one object a sentence says. A mandatory has one clause. -/
def saidOf (sp : List (Words × Words)) (res : Resolve) : Verbalization.Obj → Option Said
  | .choice h x cs => some ⟨h, x, cs.map fun c => (0, worded sp res x c)⟩
  | .choiceOf h [] x as => (as.mapM fun a => (Verbalization.disjRole false x a).map (·, a)).map (⟨h, x, ·⟩)
  | .disj e x as => (as.mapM fun a => (Verbalization.disjRole e x a).map (·, a)).map (⟨.atLeastOne, x, ·⟩)
  | _ => none

/-- A constraint over one clause: the roles it spans, the role whose players it bounds, whether there is at most one of
them, and whether there is one. -/
structure Counted where
  spans : List Nat
  free : Nat
  unique : Bool
  must : Bool
  a : Atom

/-- Whether a quantifier says no number but one. -/
def ofOne : Verbalization.Quant → Bool
  | .atMostOne | .exactlyOne | .atLeastOne | .some | .atMost 1 | .atLeast 1 | .between 0 1 | .between 1 1 => true
  | _ => false

/-- A constraint over one clause by the binder of the role it bounds. -/
def boundBy (spans : List Nat) (free : Nat) (a : Atom) : Verbalization.Q → Option Counted
  | .quant q => if ofOne q then some ⟨spans, free, uniqQ q, mandQ q, a⟩ else none
  | .some => some ⟨spans, free, false, true, a⟩
  | _ => none

/-- The roles of which p holds, and the one of which it does not. -/
def butFor (n : Nat) (p : Nat → Bool) : Option (List Nat × Nat) :=
  match (List.range n).partition p with
  | (ks, [j]) => some (ks, j)
  | _ => none

/-- The constraint over one clause a sentence says, where it says no number but one. -/
def countedOf : Verbalization.Obj → Option Counted
  | .quantified q a p adj b t => boundBy [0] 1 ⟨⟨a, [(p, adj, b)], t⟩, [{ q := .that }, { q := .quant q }]⟩ (.quant q)
  | .forEach _ _ a => do
    let (ks, j) ← butFor a.ts.length fun j => a.ts[j]?.any (·.q == .that)
    let t ← a.ts[j]?
    boundBy ks j a t.q
  | .combination ns r => do
    let (ks, j) ← butFor (nounsOf r).length fun j => ns.contains (nounAt r j)
    guard (ks.length == ns.length)
    some ⟨ks, j, true, false, ⟨r, (nounsOf r).map fun _ => { q := .that }⟩⟩
  | _ => none

/-- Whether clauses say of a subtype what the readings declare of its supertypes: each says a fact type, or that an
instance is another, and one of them by a reading no sentence declares. -/
def inherited (sp : List (Words × Words)) (res : Resolve) (as : List Atom) : Bool :=
  let is := fun (a : Atom) => (subAtomIn sp a).isSome
  (as.all fun a => is a || says sp res a.r) && as.any fun a => !is a && (res a.r).isNone

/-- More than the roles of each clause. -/
def width (as : List Atom) : Nat := (as.map (·.ts.length)).foldl max 0 + 1

/-- Each who is in a type plays a role, or one of several: whoever is one of the type, and of whom the other clauses do
not hold, is one of whom the first does, its clause read in full. -/
def must (sp refs : List (Words × Words)) (res : Resolve) (x : Words) (c : Nat × Atom) (rest : List (Nat × Atom)) : Verbalization.Obj :=
  let w := width (c.2 :: rest.map (·.2))
  let first := raiseAtom sp refs res [] ((rest.length + 2) * w) (false, own [c.1] 1 c.2)
  .jrule false (first.1 :: first.2) ((false, ⟨isReading x instanceNoun, [{ q := .that }, { q := .that, sub := some 0 }]⟩) ::
    rest.zipIdx.map fun ((j, a), i) => (true, match (subAtomIn sp a).map (·.2), a.ts with
      | some n, t :: _ => isOne res true x { q := .that, sub := t.sub } n
      | _, _ => own [j] (1 + (i + 1) * w) a))

/-- No two of several clauses hold of one object. One that says a fact is said first. -/
def noTwo (sp : List (Words × Words)) (duty : Bool) (as : List (Nat × Atom)) : List Verbalization.Obj :=
  let w := width (as.map (·.2))
  (pairsOf (as.zipIdx.map fun ((j, a), i) => own [j] (1 + i * w) a)).map fun (a, b) =>
    .impossible duty (if (subAtomIn sp a).isSome then [b, a] else [a, b])

/-- No two facts agree at the roles a constraint spans and differ at the other. -/
def alike (duty : Bool) (c : Counted) : Verbalization.Obj :=
  let w := width [c.a]
  .impossible duty [own c.spans 1 c.a, own c.spans (1 + w) c.a,
    differ (nounAt c.a.r c.free) (1 + c.free) (1 + w + c.free)]

/-- What a ring constraint says of two, or three, of a type, each named by a variable: that some facts are not there
together, or that one follows from others. A reflexive one is over who plays the role, and an acyclic one over the pairs
that facts lead between, so neither is a test of a few facts. -/
def ringed (sp refs : List (Words × Words)) (res : Resolve) (duty : Bool) (k : Verbalization.Ring) (r : BReading) :
    Option (List Verbalization.Obj) :=
  let fact := fun i j => (⟨r, [{ q := .that, sub := some i }, { q := .that, sub := some j }]⟩ : Atom)
  let follows := fun (c : Atom) (as : List Atom) =>
    let first := raiseAtom sp refs res [] 4 (false, c)
    Verbalization.Obj.jrule false (first.1 :: first.2) (as.map (false, ·))
  match k with
  | .irreflexive => some [.impossible duty [fact 1 1]]
  | .asymmetric => some [.impossible duty [fact 1 2, fact 2 1]]
  | .antisymmetric => some [.impossible duty [fact 1 2, fact 2 1, differ r.head 1 2]]
  | .intransitive => some [.impossible duty [fact 1 2, fact 2 3, fact 1 3]]
  | .symmetric => some [follows (fact 2 1) [fact 1 2]]
  | .transitive => some [follows (fact 1 3) [fact 1 2, fact 2 3]]
  | .reflexive | .acyclic => none

/-- The subtypes that a list of exclusive ones names and no sentence declares, `{Cat, Dog} are mutually exclusive subtypes
of Animal`: the list declares them. -/
def listed (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  let known := objs.filterMap fun | .subtype a _ => some a | _ => none
  objs.flatMap fun
    | .exclusiveSubtypes subs sup => (subs.filter (!known.contains ·)).map (.subtype · sup)
    | _ => []

/-- A constraint said of a subtype about what its supertype does, as the tests it is. Any other sentence says none of
them. -/
def tests (sp refs : List (Words × Words)) (res : Resolve) (duty : Bool) (o : Verbalization.Obj) : Option (List Verbalization.Obj) :=
  match saidOf sp res o, countedOf o with
  | some s, _ =>
    if !inherited sp res (s.as.map (·.2)) then none else
    some ((if exclH s.holds then noTwo sp duty s.as else []) ++
      match inclH s.holds, s.as with
      | true, c :: rest => [must sp refs res s.x c rest]
      | _, _ => [])
  | none, some c =>
    if !inherited sp res [c.a] then none else
    match c.must, c.spans with
    | true, [j] => some ((if c.unique then [alike duty c] else []) ++ [must sp refs res (nounAt c.a.r j) (j, c.a) []])
    | true, _ => none
    | false, _ => some [alike duty c]
  | none, none => match o with
    | .ring k r => if !inherited sp res [⟨r, []⟩] then none else ringed sp refs res duty k r
    | _ => none

/-- A sentence as it is tested: a constraint said of a subtype about what its supertype does as the sentences it is
equivalent to, under a modality or not, and any other as it is. -/
def restated (sp refs : List (Words × Words)) (res : Resolve) : Verbalization.Obj → List Verbalization.Obj
  | .deontic .obligatory o => match tests sp refs res true o with
    | some os => os.map fun
      | .impossible d as => .impossible d as
      | o => .deontic .obligatory o
    | none => [.deontic .obligatory o]
  | o => (tests sp refs res false o).getD [o]

theorem inherited_known {sp : List (Words × Words)} {res : Resolve} {as : List Atom}
    (h : ∀ a ∈ as, (subAtomIn sp a).isSome = true ∨ (res a.r).isSome = true) : inherited sp res as = false := by
  simp only [inherited, Bool.and_eq_false_iff, List.any_eq_false]
  refine Or.inr fun a ha => ?_
  rcases h a ha with h | h
  · simp [h]
  · simp [Option.isNone_eq_false_iff.mpr h]

/-- A constraint each of whose clauses is said in a declared reading, or says what its object is, is as it is said. -/
theorem restated_known {sp refs : List (Words × Words)} {res : Resolve} {o : Verbalization.Obj}
    (hs : ∀ s, saidOf sp res o = some s → ∀ a ∈ s.as, (subAtomIn sp a.2).isSome = true ∨ (res a.2.r).isSome = true)
    (hc : ∀ c, countedOf o = some c → (res c.a.r).isSome = true)
    (hr : ∀ k r, o = .ring k r → (res r).isSome = true) (duty : Bool) : tests sp refs res duty o = none := by
  unfold tests
  split
  · rename_i s h
    rw [inherited_known (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hs s h b hb)]
    rfl
  · rename_i c _ h
    rw [inherited_known fun a ha => by
      rw [List.mem_singleton.mp ha]
      exact Or.inr (hc c h)]
    rfl
  · split
    · rename_i k r _ _
      rw [inherited_known fun a ha => by
        rw [List.mem_singleton.mp ha]
        exact Or.inr (hr k r rfl)]
      rfl
    · rfl

end Core.Subjects
