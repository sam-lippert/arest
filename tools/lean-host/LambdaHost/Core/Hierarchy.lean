import LambdaHost.Core.Readings
import LambdaHost.Core.Controls
/-
THE VIEW HIERARCHY IS THE UNIQUENESS STRUCTURE (the paper's Corollary 3). f is a child of g where a binary fact type of
f and g carries a uniqueness constraint on f's role alone, `Each f pred at most one g` or, where f's role is not the
reading's first, `For each f, at most one g pred that f`, said in any reading that names the fact type, the one it is
declared in or an alternate (functionalsOf, childOfR, child_of_sentence, child_of_forEach): the mapping's foreign
key. The schema the readings compile to holds that constraint on one of the fact type's two roles
(functional_uc, functional_lt), the role whose noun is f, the other's being g (functional_nouns), so over every
population that validates, as every population the app commits does, the fact type maps each f to at most one g
(functional_one); on a fact type's first role, whose facts are pairs, that one is the value second reads off it, as the
app's machine reads an entity's stored status and a transition's event and target. Every uniqueness constraint the
schema holds on one role alone is such a sentence's (uc_functional), so the child relation is exactly the single-role
uniqueness the app validates. The ranking of the entity types the readings declare by that child relation is
Admissibility's (ranks, viewHierarchy).

The relational controls are the same uniqueness read at each role (Theorem 2, for the relational controls). Each binary
fact type the readings declare is a relation navigation reads (relsOf), with its roles' nouns as the fact type is
declared, and only those (rel_declared, declared_rel); at each of its roles, a uniqueness spans that role alone exactly
where the app validates one there (rel_unique), so over every population the app commits, a role with one relates each
of its players to at most one of the other's (rel_one). By that multiplicity Admissibility's nav gives the relational
controls at a role: the peer, the children and their collection, or the collection, a one-to-one fact type giving all
three. A value type's role is read as an entity type's is, so an entity's peer at a role whose other player is a value
type names a value, a column of the entity's table and not an entity. An entity's types are those the population's
instance facts give it (typesIn), a supertype among them where the population holds that instance fact too, and a noun
names the type whose name is its words, spaced (nounName). Both kinds of control are read over the entities the
population holds an instance fact of (appPop): the transition controls over them are those over the entities of the
machine's types (links_appPop), so an entity of a type no machine is for has no transition control, and it has
relational controls where its types play a role of a binary fact type and the caller may read; and reading, as
Admissibility authorizes it over the app's grants, is what the app lets a caller read (read_gate), wherever the schema
declares a user exactly where the population designates an authorization fact type.
-/
namespace Core
open Verbalization (Words)

/-- The fact types the readings make functional, each with the role the functional noun plays and the nouns of the two
roles, the functional one first: a uniqueness spanning one role (`Each A pred at most one B`, or
`For each A, at most one B pred that A`), said in the reading the fact type is declared in or an alternate, as the
schema compiles it (ucOf). -/
def functionalsOf (objs : List Verbalization.Obj) : List (String × Nat × Words × Words) :=
  objs.flatMap fun o => match o with
    | .quantified q a p adj b t =>
      if uniqQ q then (firstRole (Join.resolve objs (qReading a p adj b t))).toList.map fun kj => (kj.1, kj.2, a, b)
      else []
    | .forEach _ _ a =>
      match spanOf a with
      | some (i, b) =>
        if uniqB b then (roleAt (Join.resolve objs a.r) i).toList.map fun kj =>
          (kj.1, kj.2, nounAt a.r i, nounAt a.r (1 - i))
        else []
      | none => []
    | _ => []

/-- f is a child of g where a functional fact type maps f's role to g: the mapping's foreign key. -/
def childOfR (objs : List Verbalization.Obj) (f g : Words) : Bool :=
  (functionalsOf objs).any fun x => x.2.2.1 == f && x.2.2.2 == g

/-- A uniqueness sentence said in a reading that names a fact type, the one it is declared in or an alternate, makes
the role its first role is functional, and its first noun a child of its second. -/
theorem child_of_sentence {objs : List Verbalization.Obj} {q : Verbalization.Quant} {a p adj b t : Words}
    (ho : Verbalization.Obj.quantified q a p adj b t ∈ objs) (hq : uniqQ q = true) {k : String}
    {pq : Option (List Nat × List Nat)} (h : Join.resolve objs (qReading a p adj b t) = some (k, pq)) :
    ∃ j, firstRole (Join.resolve objs (qReading a p adj b t)) = some (k, j) ∧ (k, j, a, b) ∈ functionalsOf objs ∧
      childOfR objs a b = true := by
  have hj : ∃ j, firstRole (Join.resolve objs (qReading a p adj b t)) = some (k, j) := by
    rw [h]
    cases pq with
    | none => exact ⟨0, rfl⟩
    | some pq =>
      obtain ⟨p', q'⟩ := pq
      obtain ⟨prim, -, hp⟩ := resolve_alt h
      have hl := (permOf_length hp).1
      cases p' with
      | nil => simp [qReading, Join.nounsOf] at hl
      | cons j _ => exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := hj
  have hf : (k, j, a, b) ∈ functionalsOf objs := List.mem_flatMap.mpr ⟨_, ho, by simp [hq, hj]⟩
  exact ⟨j, hj, hf, List.any_eq_true.mpr ⟨_, hf, by simp⟩⟩

/-- A For-each uniqueness said in a binary reading that names a fact type, the one it is declared in or an alternate,
makes the role whose noun it says after "that" functional, and that noun a child of the other role's. -/
theorem child_of_forEach {objs : List Verbalization.Obj} {xs : List Words} {x : Words} {a : Verbalization.Atom}
    (ho : Verbalization.Obj.forEach xs x a ∈ objs) {i : Nat} {b : Verbalization.Q} (hs : spanOf a = some (i, b))
    (hb : uniqB b = true) {k : String} {pq : Option (List Nat × List Nat)} (h : Join.resolve objs a.r = some (k, pq)) :
    ∃ j, roleAt (Join.resolve objs a.r) i = some (k, j) ∧
      (k, j, nounAt a.r i, nounAt a.r (1 - i)) ∈ functionalsOf objs ∧
        childOfR objs (nounAt a.r i) (nounAt a.r (1 - i)) = true := by
  obtain ⟨hi, hn⟩ := spanOf_spec hs
  obtain ⟨j, hj⟩ := roleAt_some h (by omega : i < (Join.nounsOf a.r).length)
  have hf : (k, j, nounAt a.r i, nounAt a.r (1 - i)) ∈ functionalsOf objs :=
    List.mem_flatMap.mpr ⟨_, ho, by simp [hs, hb, hj]⟩
  exact ⟨j, hj, hf, List.any_eq_true.mpr ⟨_, hf, by simp⟩⟩

/-- The entity types the readings declare. -/
def entityTypesOf (objs : List Verbalization.Obj) : List Words :=
  objs.filterMap fun o => match o with
    | .entityType n _ => some n
    | _ => none

/-- The entity types the readings declare with a reference scheme of their own, a reference mode said
(`Agent(.id) is an entity type`); a subtype declared with none (`Reading is an entity type`) is identified as its
supertype is. -/
def schemedTypesOf (objs : List Verbalization.Obj) : List Words :=
  objs.filterMap fun o => match o with
    | .entityType n m => if m = "" then none else some n
    | _ => none

/-- A binary fact type's two roles with x at role 0 where j is 0 and at role 1 otherwise, and y at the other: a fact,
or the fact type's nouns. -/
def atRole {α : Type} (j : Nat) (x y : α) : List α := if j = 0 then [x, y] else [y, x]

/-- A functional fact type's uniqueness is one the app validates. -/
theorem functional_uc (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : (k, [j]) ∈ (schemaOf objs).ucs := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, ho, hk⟩ := h
  simp only [schemaOf, List.mem_flatMap]
  refine ⟨o, ho, ?_⟩
  match o, hk with
  | .quantified q a' p adj b' t, hk =>
    simp only at hk
    split at hk
    · rename_i hq
      simp only [ucOf, hq, ite_true]
      obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      exact List.mem_map.mpr ⟨_, hkj, rfl⟩
    · simp at hk
  | .forEach xs x a, hk =>
    simp only at hk
    split at hk
    · rename_i i b hs
      split at hk
      · rename_i hb
        simp only [ucOf, hs, hb, ite_true]
        obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
        cases he
        exact List.mem_map.mpr ⟨_, hkj, rfl⟩
      · simp at hk
    · simp at hk

/-- The role a functional fact type's uniqueness spans is one of its two. -/
theorem functional_lt (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : j < 2 := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, -, hk⟩ := h
  match o, hk with
  | .quantified q a' p adj b' t, hk =>
    simp only at hk
    split at hk
    · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      have := firstRole_lt (Option.mem_toList.mp hkj)
      simpa [qReading, Join.nounsOf] using this
    · simp at hk
  | .forEach xs x a, hk =>
    simp only at hk
    split at hk
    · rename_i i b hs
      split at hk
      · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
        cases he
        obtain ⟨hi, hn⟩ := spanOf_spec hs
        have := roleAt_lt (Option.mem_toList.mp hkj) (by omega)
        omega
      · simp at hk
    · simp at hk

/-- A functional fact type, as it is declared, has the functional noun at the role its uniqueness spans and the other
noun at its other role. -/
theorem functional_nouns (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : ∃ prim, ftKey objs prim = some k ∧ Join.nounsOf prim = atRole j a b := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, -, hk⟩ := h
  match o, hk with
  | .quantified q a' p adj b' t, hk =>
    simp only at hk
    split at hk
    · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      exact firstRole_nouns (Option.mem_toList.mp hkj) (by simp [qReading, Join.nounsOf])
    · simp at hk
  | .forEach xs x a, hk =>
    simp only at hk
    split at hk
    · rename_i i b hs
      split at hk
      · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
        cases he
        obtain ⟨hi, hn⟩ := spanOf_spec hs
        exact roleAt_nouns (Option.mem_toList.mp hkj) hi hn
      · simp at hk
    · simp at hk

/-- Every uniqueness constraint the readings give on one role alone is a functional sentence's: with functional_uc,
the child relation is exactly the single-role uniqueness the app validates. -/
theorem uc_functional (objs : List Verbalization.Obj) {k : String} {j : Nat} (h : (k, [j]) ∈ (schemaOf objs).ucs) :
    ∃ a b, (k, j, a, b) ∈ functionalsOf objs := by
  simp only [schemaOf, List.mem_flatMap] at h
  obtain ⟨o, ho, hk⟩ := h
  cases o
  case quantified q a p adj b t =>
    simp only [ucOf] at hk
    split at hk
    · rename_i hq
      obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      refine ⟨a, b, List.mem_flatMap.mpr ⟨_, ho, ?_⟩⟩
      simp only [hq, ite_true]
      exact List.mem_map.mpr ⟨_, hkj, rfl⟩
    · simp at hk
  case combination ns r =>
    simp only [ucOf] at hk
    split at hk
    · split at hk <;> simp at hk
    · have := combOf_two (Option.mem_toList.mp hk)
      simp at this
    · simp at hk
  case forEach xs x a =>
    simp only [ucOf] at hk
    split at hk
    · rename_i i b hs
      split at hk
      · rename_i hb
        obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
        cases he
        refine ⟨nounAt a.r i, nounAt a.r (1 - i), List.mem_flatMap.mpr ⟨_, ho, ?_⟩⟩
        simp only [hs, hb, ite_true]
        exact List.mem_map.mpr ⟨_, hkj, rfl⟩
      · simp at hk
    · split at hk
      · rename_i i b hf
        split at hk
        · obtain ⟨⟨k', j'⟩, -, he⟩ := List.mem_map.mp hk
          simp only [Prod.mk.injEq] at he
          exact absurd he.2 (butOne_ne (by have := freeOf_two hf; omega))
        · simp at hk
      · simp at hk
  all_goals simp [ucOf] at hk

theorem atRole_at {α : Type} {j : Nat} (hj : j < 2) (x y : α) : (atRole j x y)[j]? = some x := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [atRole]

theorem atRole_inj {α : Type} {j : Nat} {x y y' : α} (h : atRole j x y = atRole j x y') : y = y' := by
  by_cases hj : j = 0 <;> simp_all [atRole]

/-- Over a population that validates, a functional fact type maps each entity at its functional role to at most one;
on a first role, whose facts are pairs, that one is the value second reads off it. -/
theorem functional_one (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) (M : List Fact) (hv : validSpec (schemaOf objs) M = true) :
    (∀ x y y', atRole j x y ∈ ofType M k → atRole j x y' ∈ ofType M k → y' = y) ∧
      (j = 0 → Binary M k → ∀ x y, [x, y] ∈ ofType M k → second M k x = some y) := by
  have hj := functional_lt objs h
  have hU := uc_of_valid_at hv (functional_uc objs h)
  refine ⟨fun x y y' hy hy' => ?_, fun h0 hb x y hxy => ?_⟩
  · exact atRole_inj (uc_unique hU hy' hy (by simp [atRole_at hj]) (by simp [atRole_at hj]))
  · subst h0
    exact second_of_uc hU hb hxy

/-! ## The relational controls are the multiplicity -/

/-- A noun's name: its words, spaced. -/
def nounName (n : Words) : String := " ".intercalate n

/-- The binary fact types the readings declare, as navigation reads them: the nouns of the two roles as the fact type is
declared, and whether the schema the readings compile to holds a uniqueness on each role alone. A reading declared twice
is listed once, and a value type's role is read as an entity type's is. -/
def relsOf (objs : List Verbalization.Obj) : List Admissibility.Rel :=
  let U := (schemaOf objs).ucs
  ((declared objs).filterMap fun r =>
    match Join.nounsOf r, ftKey objs r with
    | [a, b], some k => some ⟨k, nounName a, nounName b, U.contains (k, [0]), U.contains (k, [1])⟩
    | _, _ => none).eraseDups

/-- The types M's instance facts give an entity. -/
def typesIn (io : String) (M : List Fact) (e : String) : List String :=
  (ofType M io).filterMap fun r => match r with
    | [x, t] => if x = e then some t else none
    | _ => none

/-- The population Theorem 2 reads for both kinds of control: the entities M holds an instance fact of; the status of
one of a type the machine is for, as admPop reads it; and the grants M holds. -/
def appPop (N : Machine) (M : List Fact) : Admissibility.Population where
  holds := ((ofType M N.instOf).filterMap (·.head?)).eraseDups
  status e := if ofMachine N M e then (admPop N M).status e else none
  grants := fireGrants M

theorem mem_relsOf {objs : List Verbalization.Obj} {r : Admissibility.Rel} :
    r ∈ relsOf objs ↔ ∃ prim ∈ declared objs, ∃ a b k, Join.nounsOf prim = [a, b] ∧ ftKey objs prim = some k ∧
      r = ⟨k, nounName a, nounName b, (schemaOf objs).ucs.contains (k, [0]),
        (schemaOf objs).ucs.contains (k, [1])⟩ := by
  unfold relsOf
  simp only [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨prim, hp, hr⟩
    split at hr
    next a b k hn hk =>
      simp only [Option.some.injEq] at hr
      exact ⟨prim, hp, a, b, k, hn, hk, hr.symm⟩
    next => simp at hr
  · rintro ⟨prim, hp, a, b, k, hn, hk, rfl⟩
    exact ⟨prim, hp, by simp [hn, hk]⟩

/-- At a role of a binary fact type the readings declare, a uniqueness spans the role alone exactly where the app
validates one there. -/
theorem rel_unique {objs : List Verbalization.Obj} {r : Admissibility.Rel} (hr : r ∈ relsOf objs) {i : Nat}
    (hi : i < 2) : r.unique i = true ↔ (r.factType, [i]) ∈ (schemaOf objs).ucs := by
  obtain ⟨prim, -, a, b, k, -, -, rfl⟩ := mem_relsOf.mp hr
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Admissibility.Rel.unique]

/-- Each relation navigation reads is a binary fact type the readings declare, its roles' nouns as declared. -/
theorem rel_declared {objs : List Verbalization.Obj} {r : Admissibility.Rel} (hr : r ∈ relsOf objs) :
    ∃ prim a b, prim ∈ declared objs ∧ ftKey objs prim = some r.factType ∧ Join.nounsOf prim = [a, b] ∧
      r.first = nounName a ∧ r.second = nounName b := by
  obtain ⟨prim, hp, a, b, k, hn, hk, rfl⟩ := mem_relsOf.mp hr
  exact ⟨prim, a, b, hp, hk, hn, rfl, rfl⟩

/-- Every binary fact type the readings declare is a relation navigation reads. -/
theorem declared_rel {objs : List Verbalization.Obj} {prim : Verbalization.BReading} {a b : Words}
    (hp : prim ∈ declared objs) (hn : Join.nounsOf prim = [a, b]) :
    ∃ r ∈ relsOf objs, ftKey objs prim = some r.factType ∧ r.first = nounName a ∧ r.second = nounName b := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hp)
  have hk : ftKey objs prim = some (ftName (objectified objs) (declared objs) prim i) := by simp [ftKey, hi]
  exact ⟨_, mem_relsOf.mpr ⟨prim, hp, a, b, _, hn, hk, rfl⟩, hk, rfl, rfl⟩

/-- Over a population that validates, a role with a uniqueness alone relates each of its players to at most one. -/
theorem rel_one {objs : List Verbalization.Obj} {r : Admissibility.Rel} (hr : r ∈ relsOf objs) {i : Nat} (hi : i < 2)
    (hu : r.unique i = true) {M : List Fact} (hv : validSpec (schemaOf objs) M = true) :
    ∀ x y y', atRole i x y ∈ ofType M r.factType → atRole i x y' ∈ ofType M r.factType → y' = y := by
  intro x y y' hy hy'
  have hU := uc_of_valid_at hv ((rel_unique hr hi).mp hu)
  exact atRole_inj (uc_unique hU hy' hy (by simp [atRole_at hi]) (by simp [atRole_at hi]))

theorem mem_admPop_holds {N : Machine} {M : List Fact} {e : String} :
    e ∈ (admPop N M).holds ↔ ofMachine N M e = true := by
  simp only [admPop, List.mem_filter, List.mem_eraseDups, List.mem_filterMap, and_iff_right_iff_imp]
  intro h
  simp only [ofMachine, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, hh, -⟩ := h
  exact ⟨r, hr, hh⟩

/-- The transition links over the entities M holds are those over the entities of the machine's types: an entity of a
type no machine is for has none. -/
theorem links_appPop (S : Admissibility.Schema) (N : Machine) (M : List Fact) (c e : String) :
    Admissibility.links S (appPop N M) c e = Admissibility.links S (admPop N M) c e := by
  unfold Admissibility.links
  by_cases hm : ofMachine N M e = true
  · have h1 : e ∈ (admPop N M).holds := mem_admPop_holds.mpr hm
    have h2 : e ∈ (appPop N M).holds := by
      simp only [appPop, List.mem_eraseDups, List.mem_filterMap]
      simp only [ofMachine, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨r, hr, hh, -⟩ := hm
      exact ⟨r, hr, hh⟩
    have hs : (appPop N M).status e = (admPop N M).status e := by simp [appPop, hm]
    have hg : Admissibility.authorized S (appPop N M) c = Admissibility.authorized S (admPop N M) c := rfl
    simp [h1, h2, hs, hg]
  · have h1 : e ∉ (admPop N M).holds := fun h => hm (mem_admPop_holds.mp h)
    have hs : (appPop N M).status e = none := by simp [appPop, hm]
    simp [h1, hs]

/-- A grant M holds is a grant row of a caller other than the empty one. -/
theorem fireGrants_contains (M : List Fact) (c l : String) :
    (fireGrants M).contains (c, l) = (c != "" && (grantRows M).contains [c, l]) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, Bool.and_eq_true, bne_iff_ne, ne_eq, fireGrants, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    match r, he with
    | [c', l'], he =>
      by_cases hx : c' = ""
      · simp [hx] at he
      · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hx, hr⟩
  · rintro ⟨hc, hr⟩
    exact ⟨[c, l], hr, by simp [hc]⟩

/-- Reading, as Admissibility authorizes it over the app's grants, is what the app lets a caller read, wherever the
schema declares a user exactly where M designates an authorization fact type. -/
theorem read_gate (N : Machine) (M : List Fact) (du : Bool) (hd : du = !(designRows M).isEmpty) (c : String) :
    Admissibility.authorized (admSchema N du M) (appPop N M) c readOp = mayRead c M := by
  unfold Admissibility.authorized mayRead
  simp only [admSchema, appPop, fireGrants_contains]
  cases he : (designRows M).isEmpty <;> simp [hd, he]

end Core
