import LambdaHost.Core.Hierarchy
import LambdaHost.Core.FactTypes
/-
RMAP: EACH ENTITY ITS OWN CELL, THE ROW OF FACTS DEPENDING ON ITS KEY (the paper's Section 3, after Halpin's relational
mapping procedure: Halpin, Information Modeling and Relational Databases, 2001, Section 10.3, and the refinements of
step 0 in Section 10.4). The procedure maps a conceptual schema whose fact types are elementary, and its steps are
these:
  0 Absorb subtypes into their top supertype (0.1: binarize each unary, its role functional, a column of its player's
    table). Mentally erase all explicit primary identification schemes; treat compositely identified object types as
    "black boxes".
  1 Map each fact type with a compound uniqueness constraint to a separate table.
  2 Group the fact types with functional roles attached to the same object type into one table, keyed on the object
    type's identifier. Map 1:1 cases to a single table, generally favoring fewer nulls.
  3 Map each independent object type with no functional roles to a separate table.
  4 Unpack each "black box column" into its component attributes.
  5 Map all other constraints and derivation rules.
Rules 1 and 2 are why no fact is stored twice: each fact type maps to one table, and each of its facts to one row.

The map is drawn from the readings, as the view hierarchy is: each fact type a sentence declares, with the nouns of the
reading it is declared in (factTypesOf), and the uniqueness and mandatory constraints of the schema the sentences give
(schemaOf). Rules 1 and 2 leave choices open: which role a 1:1 fact type is grouped on (step 0.5 has the modeler say,
where Halpin's default, Figure 10.16, does not decide), and which uniqueness keys a separate table. So the map is stated
of any grouping that keeps the rules (Admissible): one that groups a fact type only on a functional role, a role a
uniqueness spans alone or a unary's one role, and groups each unary and each many-to-one binary on its functional role.
Halpin's default (halpinGrouping) is one (halpin_admissible): it groups a 1:1 fact type on the side of the only object
type with another functional role; where both have one, on the side of the only mandatory role, and on the first role
where neither or both are mandatory (the choice Halpin leaves open); where neither has one, it maps it to a separate
table. NORMA maps every binary with a functional role toward one of its role players, a 1:1 one never to a separate
table: it decides a 1:1 fact type by its mandatory roles and its players' preferred identifiers, and keeps, among the
choices left open, those with the fewest top-level concept types. Its shallow mappings are groupings that keep the
rules; its deep mapping, which absorbs one object type's table into another's, is not stated.

Step 0 absorbs a subtype into its supertype only where the subtype is identified through it: in mapping, Halpin requires
all specific roles attached to an entity type to be identified by its primary reference scheme (Section 10.4), so a
subtype declared with a reference scheme of its own (`Agent(.id) is an entity type`) has a table of its own, keyed on
its own identifier (absorbPairs, topOf_own). A type's table is the top of its chain of absorbing subtype pairs (topOf),
followed through each subtype's first declared supertype, a subtype sentence's or an exclusive subtype sentence's; where
the chain ends, as it does unless the subtype sentences form a cycle, an absorbed subtype is in its supertype's table
(topOf_sub).

Step 3 gives an independent type's top a reference table when the grouping supplies none and its name is free
(independentIn). An independent type can have instances identified without playing any other role. Its reference
rows are the identifiers of the type's instances (Membership.mem_referenceRowsIn). No fact type contributes
a column to a table added by this step (independentIn_no_cell). In particular a type with no functional role,
including any absorbed subtype's roles, qualifies whenever the name is free (independentIn_of_no_functional).

A fact's cell (cellOf) is its table and the values keying it there: grouped on a role, the table of the top of that
role's noun, keyed by the fact's value at the role, the entity; a separate table keyed by the values at the roles of the
first uniqueness the schema holds on it, or by all its values where it holds none. A fact has a cell where its fact type
is declared and it has as many values as the reading has nouns, and only then (cellOf_some, cellOf_isSome), so a
population of declared fact types is typed on the readings' fact types as a signature (signatureOf, Core.FactTypes)
exactly where each of its facts has a cell (typedOn_iff_cells); a fact of a unary, or of a binary with one functional
role, is in the cell of its entity, the value at that role (cellOf_functional). The store the map makes of a population
is a sequence of cells, each once (cells_nodup), with the facts whose cell it is (cellsOf): every fact of the population
that has a cell is in exactly one cell (mem_cell, one_cell), and a cell holds facts of the population alone (of_cell),
so the population is the cells' facts together with the facts that have no cell, of no declared fact type or with a
number of values its reading does not have. Over a population that validates, as every population the app commits does,
a cell holds at most one fact of each fact type (cell_row): it is one row, at most one value for each fact type grouped
there, which depends on the key. A cell of an object type's table is keyed by one entity, the value at a role its noun
plays (cellOf_object), so every fact grouped into a top type's table about one entity is in that entity's one cell. A
binary fact type grouped into an object type's table gives it a column for the other role's player, a reference to it
where that player is an entity type, the map's foreign key; the column is the view hierarchy's child relation
(key_child, Corollary 3).

Not stated: that a row is in the paper's third normal form, which the map gives where the fact types are elementary,
past each column depending on the key, each uniqueness the schema holds being a key of its table, and a separate table
under the arity check having one column outside its key at most (Core.Csdp: uc_key, ownKey_long), a dependency the
schema does not declare not being seen; whether a referenced type has a table of its own; step 0.1's merging of
exclusive unaries into one column, and its relative closure; step 0.2 and step 4's unpacking of compound keys; step 5,
which the core holds as the schema's constraints, rules and tests over facts, not as table constraints, among them a
subtype's qualified optional columns; which derived fact types are stored (step 0.4), the map storing every declared
fact type, as the core's create commits the facts the rules derive, so a derived fact type's functional roles count
toward Halpin's 1:1 default; absorption overrides (step 0.3), separation and partition, past a subtype with a reference
scheme of its own; an objectified fact type's table, which Halpin's map makes one with the table of the type that
objectifies it, keyed on the fact type's uniqueness, where this map groups the fact type as any other, under that type's
name (nameOf); and the names, data types and nullability of tables and columns.
-/
namespace Core
open Verbalization (Words BReading)

/-! ### The fact types the map is drawn from -/

/-- The fact types the readings declare, each its name and the nouns of the reading it is declared in. -/
def factTypesOf (objs : List Verbalization.Obj) : List (String × List Words) :=
  (declared objs).filterMap fun r => (ftKey objs r).map fun k => (k, Join.nounsOf r)

/-- The reading a fact type name names: the declared reading whose name it is. -/
def readingOf (objs : List Verbalization.Obj) (k : String) : Option BReading :=
  (declared objs).find? fun r => ftKey objs r == some k

theorem readingOf_some {objs : List Verbalization.Obj} {k : String} {r : BReading} (h : readingOf objs k = some r) :
    r ∈ declared objs ∧ ftKey objs r = some k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem readingOf_of {objs : List Verbalization.Obj} {prim : BReading} {k : String} (hp : prim ∈ declared objs)
    (hk : ftKey objs prim = some k) : readingOf objs k = some prim := by
  cases h : readingOf objs k with
  | none =>
    have := List.find?_eq_none.mp h prim hp
    simp [hk] at this
  | some r => exact congrArg some ((ftKey_some hk).2 r (readingOf_some h).2)

/-- The readings' fact types as a signature (Core.FactTypes): each declared fact type, its players the nouns of the
reading it is declared in. -/
def signatureOf (objs : List Verbalization.Obj) : List FactType :=
  (declared objs).filterMap fun r => (ftKey objs r).map fun k => ⟨k, Join.nounsOf r⟩

private theorem find_keyed (key : BReading → Option String) (nn : BReading → List Words) (k : String) :
    ∀ L : List BReading, (L.filterMap fun r => (key r).map fun k' => (⟨k', nn r⟩ : FactType)).find? (·.name == k) =
      (L.find? fun r => key r == some k).map fun r => ⟨k, nn r⟩
  | [] => rfl
  | r :: rs => by
    cases hr : key r with
    | none => simp [hr, find_keyed key nn k rs]
    | some k' =>
      by_cases hk : k' = k
      · subst hk; simp [hr]
      · have hb : (k' == k) = false := by simpa using hk
        simp [hr, hk, find_keyed key nn k rs]

/-- The signature declares, of a name, the fact type of the reading that name names. -/
theorem sigOf_signatureOf (objs : List Verbalization.Obj) (k : String) :
    sigOf (signatureOf objs) k = (readingOf objs k).map fun r => ⟨k, Join.nounsOf r⟩ :=
  find_keyed (ftKey objs) Join.nounsOf k (declared objs)

/-! ### Step 0: subtypes absorbed into their top supertype -/

/-- The top of a type's subtype chain, followed through each type's first declared supertype, at most n steps. -/
def topIn (sp : List (Words × Words)) : Nat → Words → Words
  | 0, t => t
  | n + 1, t => match sp.lookup t with
    | some s => topIn sp n s
    | none => t

/-- The subtype pairs the readings declare, each subtype with its supertype, in the order said: a subtype sentence's,
and each of an exclusive subtype sentence's. -/
def subtypePairs (objs : List Verbalization.Obj) : List (Words × Words) :=
  objs.flatMap fun o => match o with
    | .subtype a b => [(a, b)]
    | .exclusiveSubtypes subs sup => subs.map (·, sup)
    | _ => []

/-- The subtype pairs a subtype is absorbed along: those of a subtype with no reference scheme of its own. In mapping,
Halpin requires all specific roles attached to an entity type to be identified by its primary reference scheme (Section
10.4), so a subtype declared with a scheme of its own (`Agent(.id) is an entity type`), identified by it rather than
through its supertype, is not absorbed: its table is its own. -/
def absorbPairs (objs : List Verbalization.Obj) : List (Words × Words) :=
  (subtypePairs objs).filter fun p => !(schemedTypesOf objs).contains p.1

/-- The object type whose table a type's facts are grouped into: the top of its chain of absorbing subtype pairs,
followed at most as many steps as there are such pairs. -/
def topOf (objs : List Verbalization.Obj) (t : Words) : Words :=
  topIn (absorbPairs objs) (absorbPairs objs).length t

theorem topIn_stable {sp : List (Words × Words)} :
    ∀ {n : Nat} {t : Words}, sp.lookup (topIn sp n t) = none → topIn sp (n + 1) t = topIn sp n t
  | 0, t, h => by
    simp only [topIn] at h
    simp [topIn, h]
  | n + 1, t, h => by
    cases hl : sp.lookup t with
    | none => simp [topIn, hl]
    | some s =>
      have e : topIn sp (n + 1) t = topIn sp n s := by simp [topIn, hl]
      rw [e] at h
      rw [show topIn sp (n + 1 + 1) t = topIn sp (n + 1) s by simp [topIn, hl], e]
      exact topIn_stable h

theorem lookup_none_of {l : List (Words × Words)} {t : Words} (h : ∀ p ∈ l, p.1 ≠ t) : l.lookup t = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    have hk : (t == k) = false := by
      have hne : k ≠ t := h (k, v) List.mem_cons_self
      cases e : (t == k) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp e).symm hne
    simp only [List.lookup, hk]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A type declared with a reference scheme of its own is the top of its chain: its table is its own. -/
theorem topOf_own {objs : List Verbalization.Obj} {t : Words} (h : t ∈ schemedTypesOf objs) : topOf objs t = t := by
  have hl : (absorbPairs objs).lookup t = none := lookup_none_of fun p hp e => by
    have hc := (List.mem_filter.mp hp).2
    rw [e] at hc
    simp at hc
    exact hc h
  unfold topOf
  cases (absorbPairs objs).length with
  | zero => rfl
  | succ n => simp [topIn, hl]

/-- A subtype whose chain ends, and which is absorbed, is in its supertype's table: its top is its first declared
supertype's. -/
theorem topOf_sub {objs : List Verbalization.Obj} {a b : Words} (h : (absorbPairs objs).lookup a = some b)
    (he : (absorbPairs objs).lookup (topOf objs a) = none) : topOf objs a = topOf objs b := by
  obtain ⟨n, hn⟩ : ∃ n, (absorbPairs objs).length = n + 1 := by
    cases hs : absorbPairs objs with
    | nil => rw [hs] at h; simp at h
    | cons p ps => exact ⟨ps.length, by simp⟩
  unfold topOf at he ⊢
  rw [hn] at he ⊢
  have e : topIn (absorbPairs objs) (n + 1) a = topIn (absorbPairs objs) n b := by simp [topIn, h]
  rw [e] at he ⊢
  exact (topIn_stable he).symm

/-! ### Steps 1 and 2: the fact types grouped into tables -/

/-- A grouping of the fact types into tables: for a fact type's name and the nouns of the reading it is declared in,
the role whose player's table it is grouped into, or none for a separate table. -/
abbrev Grouping := String → List Words → Option Nat

/-- What a grouping gives for each of some fact types, found by the fact type's name. -/
def Grouping.found (g : Grouping) : List (String × List Words) → Std.HashMap String (List Words × Option Nat)
  | [] => {}
  | x :: xs => (g.found xs).insert x.1 (x.2, g x.1 x.2)

/-- A grouping asked through what was found of it. The table is an argument, so that the caller holds it: one bound in
here would be made again each time the grouping is asked. -/
def Grouping.through (g : Grouping) (found : Std.HashMap String (List Words × Option Nat)) : Grouping := fun k ns =>
  match found[k]? with
  | some (ms, j) => if ms == ns then j else g k ns
  | none => g k ns

theorem Grouping.found_gives (g : Grouping) : ∀ (fts : List (String × List Words)) {k : String}
    {v : List Words × Option Nat}, (g.found fts)[k]? = some v → v.2 = g k v.1
  | [], _, _, h => by simp [found] at h
  | x :: xs, k, v, h => by
    simp only [found, Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i he
      cases h
      rw [← eq_of_beq he]
    · exact found_gives g xs h

/-- It is the same grouping. -/
theorem Grouping.through_eq (g : Grouping) (fts : List (String × List Words)) : g.through (g.found fts) = g := by
  funext k ns
  simp only [through]
  split
  · rename_i ms j h
    split
    · rename_i he
      rw [← eq_of_beq he]
      exact found_gives g fts h
    · rfl
  · rfl

/-- A role of a fact type is functional where a uniqueness spans it alone, or it is a unary's one role, which step 0.1
binarizes: the role of `A smokes` is the functional role of `A has Smoker Flag`. -/
def functional (U : List (String × List Nat)) (k : String) (ns : List Words) (j : Nat) : Bool :=
  decide (j < ns.length) && (ns.length == 1 || U.contains (k, [j]))

/-- A grouping keeps rules 1 and 2: it groups a fact type only on a functional role, so a fact type whose uniqueness
constraints are compound is a separate table, and it groups each unary and each binary with one functional role on that
role. -/
structure Admissible (objs : List Verbalization.Obj) (g : Grouping) : Prop where
  onFunctional : ∀ k ns j, g k ns = some j → functional (schemaOf objs).ucs k ns j = true
  manyToOne : ∀ k ns j, ns.length ≤ 2 → functional (schemaOf objs).ucs k ns j = true →
    (∀ i, functional (schemaOf objs).ucs k ns i = true → i = j) → g k ns = some j

/-- The top object types playing a functional role, each with the name of its fact type: Halpin's "another functional
role" of an object type is one of a fact type other than the one asked of, any the map stores, a derived one too. -/
def functionalTopsIn (U : List (String × List Nat)) (top : Words → Words) (fts : List (String × List Words)) :
    List (Words × String) :=
  fts.flatMap fun x => ((List.range x.2.length).filter (functional U x.1 x.2 ·)).filterMap fun j =>
    x.2[j]?.map fun n => (top n, x.1)

/-- Halpin's default grouping, over uniqueness constraints U, mandatory roles Mn, functional tops F and a type's top: a
unary on its role (step 0.1); a binary with one functional role on it (rule 2); a 1:1 binary as Figure 10.16 has it, on
the side of the only object type with another functional role, where both have one on the side of the only mandatory
role and otherwise the first, and where neither has one a separate table; any other fact type, its uniqueness compound
where it is elementary, a separate table (rule 1). -/
def halpinIn (U : List (String × List Nat)) (Mn : List (String × Nat)) (F : List (Words × String))
    (top : Words → Words) : Grouping := fun k ns =>
  match ns with
  | [_] => some 0
  | [a, b] =>
    if U.contains (k, [0]) && U.contains (k, [1]) then
      let ta := top a
      let tb := top b
      let o0 := F.any fun p => p.1 == ta && p.2 != k
      let o1 := F.any fun p => p.1 == tb && p.2 != k
      if o0 && !o1 then some 0
      else if o1 && !o0 then some 1
      else if !o0 && !o1 then none
      else if Mn.contains (k, 1) && !Mn.contains (k, 0) then some 1
      else some 0
    else if U.contains (k, [0]) then some 0
    else if U.contains (k, [1]) then some 1
    else none
  | _ => none

/-- functionalTopsIn, the uniqueness constraints asked as a set. -/
def functionalTopsInFast (U : List (String × List Nat)) (top : Words → Words) (fts : List (String × List Words)) :
    List (Words × String) :=
  let u := Std.HashSet.ofList U
  fts.flatMap fun x => ((List.range x.2.length).filter fun j =>
      decide (j < x.2.length) && (x.2.length == 1 || u.contains (x.1, [j]))).filterMap fun j =>
    x.2[j]?.map fun n => (top n, x.1)

@[csimp] theorem functionalTopsIn_eq_functionalTopsInFast : @functionalTopsIn = @functionalTopsInFast := by
  funext U top fts
  simp only [functionalTopsIn, functionalTopsInFast, functional, Std.HashSet.contains_ofList]

/-- A grouping, held with what it asks. -/
structure Quick where
  ask : Grouping

/-- halpinIn with each list that it looks through formed once as a set, for the fact types it is asked of. -/
def halpinQuick (U : List (String × List Nat)) (Mn : List (String × Nat)) (F : List (Words × String))
    (top : Words → Words) : Quick :=
  let u := Std.HashSet.ofList U
  let mn := Std.HashSet.ofList Mn
  let by_ := byKey (·.1) F
  ⟨fun k ns => match ns with
    | [_] => some 0
    | [a, b] =>
      if u.contains (k, [0]) && u.contains (k, [1]) then
        let o0 := (by_.getD (top a) []).any fun p => p.2 != k
        let o1 := (by_.getD (top b) []).any fun p => p.2 != k
        if o0 && !o1 then some 0
        else if o1 && !o0 then some 1
        else if !o0 && !o1 then none
        else if mn.contains (k, 1) && !mn.contains (k, 0) then some 1
        else some 0
      else if u.contains (k, [0]) then some 0
      else if u.contains (k, [1]) then some 1
      else none
    | _ => none⟩

theorem halpinQuick_ask (U : List (String × List Nat)) (Mn : List (String × Nat)) (F : List (Words × String))
    (top : Words → Words) : (halpinQuick U Mn F top).ask = halpinIn U Mn F top := by
  funext k ns
  simp only [halpinQuick, halpinIn, Std.HashSet.contains_ofList, byKey_any]

/-- Halpin's default grouping of the fact types the readings declare, every one of them stored. -/
def halpinGrouping (objs : List Verbalization.Obj) : Grouping :=
  halpinIn (schemaOf objs).ucs ((schemaOf objs).mcs.map (·.2))
    (functionalTopsIn (schemaOf objs).ucs (topOf objs) (factTypesOf objs)) (topOf objs)

theorem halpinIn_functional (U : List (String × List Nat)) (Mn : List (String × Nat)) (F : List (Words × String))
    (top : Words → Words) (k : String) (ns : List Words) (j : Nat) (h : halpinIn U Mn F top k ns = some j) :
    functional U k ns j = true := by
  match ns, h with
  | [_], h =>
    simp only [halpinIn, Option.some.injEq] at h
    subst h; simp [functional]
  | [a, b], h =>
    simp only [halpinIn] at h
    simp only [functional, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
    by_cases h0 : U.contains (k, [0]) <;> by_cases h1 : U.contains (k, [1]) <;>
      simp only [h0, h1, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
        reduceCtorEq] at h <;>
      (repeat' split at h) <;> simp_all <;> omega

theorem halpinIn_manyToOne (U : List (String × List Nat)) (Mn : List (String × Nat)) (F : List (Words × String))
    (top : Words → Words) (k : String) (ns : List Words) (j : Nat) (hl : ns.length ≤ 2)
    (hj : functional U k ns j = true) (hu : ∀ i, functional U k ns i = true → i = j) :
    halpinIn U Mn F top k ns = some j := by
  match ns, hl, hj, hu with
  | [], _, hj, _ => simp [functional] at hj
  | [_], _, hj, _ =>
    simp only [functional, List.length_cons, List.length_nil, Bool.and_eq_true, decide_eq_true_eq] at hj
    simp only [halpinIn, Option.some.injEq]; omega
  | [a, b], _, hj, hu =>
    have hj' : j < 2 ∧ U.contains (k, [j]) = true := by simpa [functional] using hj
    have hu' : ∀ i, i < 2 → U.contains (k, [i]) = true → i = j := fun i hi hc =>
      hu i (by simpa [functional, hi] using hc)
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h1 : U.contains (k, [1]) = false := by
        cases h : U.contains (k, [1]) with
        | false => rfl
        | true => exact absurd (hu' 1 (by omega) h) (by omega)
      have m0 : (k, [0]) ∈ U := by simpa using hj'.2
      have n1 : (k, [1]) ∉ U := by simpa using h1
      simp [halpinIn, m0, n1]
    · have h0 : U.contains (k, [0]) = false := by
        cases h : U.contains (k, [0]) with
        | false => rfl
        | true => exact absurd (hu' 0 (by omega) h) (by omega)
      have m1 : (k, [1]) ∈ U := by simpa using hj'.2
      have n0 : (k, [0]) ∉ U := by simpa using h0
      simp [halpinIn, m1, n0]

/-! ### The width of a table

A platform's SQLite bounds the columns of a table (Cloudflare's at 100). A table that would be wider first leaves out
subtypes, the widest first (narrow). A subtype left out has a table with its own fact types, which shares its
supertype's identifier: NORMA's choice Separate, so what is known of it as that subtype stays together, and its
supertype's table is what is known of every one of them. Only an object type with too many fact types of its own keeps
the first of them, and each other has a table of its own, which keeps every fact and every key. -/

/-- The columns of a type's table, and the subtypes below it that have tables of their own, so that the table is
within w: at each type the widest go first, and the fewest go. free are those that may be left out. -/
def narrow (w : Nat) (own : Words → Nat) (free : Words → Bool) (kids : Words → List Words) :
    Nat → Words → Nat × List Words
  | 0, t => (own t, [])
  | n + 1, t =>
    let below := ((kids t).map fun a => (a, narrow w own free kids n a)).mergeSort fun x y =>
      decide (y.2.1 < x.2.1) || (x.2.1 == y.2.1 && decide (String.join x.1 ≤ String.join y.1))
    below.foldl (fun s x => if w < s.1 && 0 < x.2.1 && free x.1 then (s.1 - x.2.1, x.1 :: x.2.2 ++ s.2)
      else (s.1, x.2.2 ++ s.2)) (own t + (below.map (·.2.1)).sum, [])

private theorem narrow_step (w : Nat) (free : Words → Bool) (hf : ∀ a, free a = true) (o : Nat) :
    ∀ (L : List (Words × Nat × List Words)) (s : Nat × List Words), s.1 ≤ max w (o + (L.map (·.2.1)).sum) →
      (L.foldl (fun s x => if w < s.1 && 0 < x.2.1 && free x.1 then (s.1 - x.2.1, x.1 :: x.2.2 ++ s.2)
        else (s.1, x.2.2 ++ s.2)) s).1 ≤ max w o
  | [], s, h => by simpa using h
  | x :: L, s, h => by
    rw [List.foldl_cons]
    refine narrow_step w free hf o L _ ?_
    simp only [List.map_cons, List.sum_cons] at h
    by_cases h1 : w < s.1 <;> by_cases h2 : 0 < x.2.1 <;> simp [h1, h2, hf] <;> omega

/-- The table is within the bound, or holds only the type's own fact types. -/
theorem narrow_width (w : Nat) (own : Words → Nat) (free : Words → Bool) (hf : ∀ a, free a = true)
    (kids : Words → List Words) (n : Nat) (t : Words) : (narrow w own free kids n t).1 ≤ max w (own t) := by
  cases n with
  | zero => simp only [narrow]; omega
  | succ n =>
    simp only [narrow]
    exact narrow_step w free hf (own t) _ _ (by simp only []; omega)

/-- The subtype pairs a table follows, without those that would make it wider than w. kept are the pairs the readings
say are absorbed, and stay. -/
def narrowed (w : Nat) (kept sps : List (Words × Words)) (g : Grouping) (fts : List (String × List Words)) :
    List (Words × Words) :=
  let first := sps.filter fun p => sps.lookup p.1 == some p.2
  let own : Std.HashMap Words Nat := fts.foldl (fun m x =>
    match (g x.1 x.2).bind (x.2[·]?) with
    | some n => m.insert n (m.getD n 0 + 1)
    | none => m) {}
  let kids : Std.HashMap Words (List Words) := first.foldl (fun m p => m.insert p.2 (p.1 :: m.getD p.2 [])) {}
  let bound : Std.HashSet Words := Std.HashSet.ofList (kept.map (·.1))
  let roots := (first.map (·.2)).eraseDups.filter fun t => (sps.lookup t).isNone
  let out : Std.HashSet Words := Std.HashSet.ofList <| roots.flatMap fun t =>
    (narrow w (own.getD · 0) (!bound.contains ·) (kids.getD · []) first.length t).2
  sps.filter fun p => kept.contains p || !out.contains p.1

theorem narrowed_sub {w : Nat} {kept sps : List (Words × Words)} {g : Grouping} {fts : List (String × List Words)}
    {p : Words × Words} (h : p ∈ narrowed w kept sps g fts) : p ∈ sps := (List.mem_filter.mp h).1

/-- A pair the readings say is absorbed is followed, however wide the table. -/
theorem narrowed_kept {w : Nat} {kept sps : List (Words × Words)} {g : Grouping} {fts : List (String × List Words)}
    {p : Words × Words} (h : p ∈ sps) (hk : p ∈ kept) : p ∈ narrowed w kept sps g fts :=
  List.mem_filter.mpr ⟨h, by simp [hk]⟩

/-- The fact types grouped into tables, each beside the object type whose table it is. -/
def placedIn (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) : List (Words × String) :=
  fts.filterMap fun x => (g x.1 x.2).bind fun j => x.2[j]?.map fun n => (top n, x.1)

/-- The fact types past the first w of each object type's table. -/
def beyond (w : Nat) (P : List (Words × String)) : List String :=
  (P.map (·.1)).eraseDups.flatMap fun T => ((P.filter (·.1 == T)).drop w).map (·.2)

/-- beyond, each table's fact types gathered once. -/
def beyondFast (w : Nat) (P : List (Words × String)) : List String :=
  let by_ := byKey (·.1) P
  (eraseDupsH (P.map (·.1))).flatMap fun T => ((by_.getD T []).drop w).map (·.2)

@[csimp] theorem beyond_eq_beyondFast : @beyond = @beyondFast := by
  funext w P
  simp only [beyond, beyondFast, eraseDupsH_eq, byKey_get]

/-- The same, as the set a grouping asks. It is computed once, where the grouping is made. -/
def beyondIn (w : Nat) (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) : Std.HashSet String :=
  Std.HashSet.ofList (beyond w (placedIn top g fts))

/-- A grouping without these fact types: each has a table of its own. -/
def less (over : Std.HashSet String) (g : Grouping) : Grouping := fun k ns => if over.contains k then none else g k ns

/-- A grouping that leaves each table at most w columns beside its key. -/
def capped (w : Nat) (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) : Grouping :=
  less (beyondIn w top g fts) g

/-- The columns a table has beside its key: with it, the 100 Cloudflare allows. -/
def tableColumns : Nat := 99

/-- It groups no fact type anywhere but where the grouping it caps does. -/
theorem capped_some {w : Nat} {top : Words → Words} {g : Grouping} {fts : List (String × List Words)} {k : String}
    {ns : List Words} {j : Nat} (h : capped w top g fts k ns = some j) : g k ns = some j := by
  simp only [capped, less] at h
  split at h
  · cases h
  · exact h

theorem placedIn_capped (w : Nat) (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) :
    placedIn top (capped w top g fts) fts =
      (placedIn top g fts).filter fun p => !(beyond w (placedIn top g fts)).contains p.2 := by
  generalize hb : beyond w (placedIn top g fts) = over
  simp only [placedIn, List.filter_filterMap]
  congr 1
  funext x
  simp only [capped, less, beyondIn, hb, Std.HashSet.contains_ofList]
  cases ho : over.contains x.1 <;> cases hg : g x.1 x.2 with
  | none => simp
  | some j => cases hn : x.2[j]? <;> simp_all [Option.filter]

/-- No table is wider than the bound. -/
theorem capped_width (w : Nat) (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) (T : Words) :
    ((placedIn top (capped w top g fts) fts).filter (·.1 == T)).length ≤ w := by
  rw [placedIn_capped]
  generalize placedIn top g fts = P
  rw [show (P.filter fun p => !(beyond w P).contains p.2).filter (·.1 == T) =
    (P.filter (·.1 == T)).filter (fun p => !(beyond w P).contains p.2) by simp only [List.filter_filter, Bool.and_comm]]
  have hd : ((P.filter (·.1 == T)).drop w).filter (fun p => !(beyond w P).contains p.2) = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp => ?_
    have hT := List.mem_filter.mp (List.mem_of_mem_drop hp)
    have : p.2 ∈ beyond w P := List.mem_flatMap.mpr ⟨T, List.mem_eraseDups.mpr
      (List.mem_map.mpr ⟨p, hT.1, by simpa using hT.2⟩), List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    simpa using this
  have hs := congrArg (fun L => (L.filter fun p => !(beyond w P).contains p.2).length)
    (List.take_append_drop w (P.filter (·.1 == T)))
  simp only [List.filter_append, hd, List.append_nil] at hs
  rw [← hs]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)

/-- Where every fact type goes: the subtype pairs along which a type is in its supertype's table, each type's table, the
functional roles, and the fact types with a table of their own because their object type's has no column left. -/
structure Placement where
  parents : List (Words × Words)
  tops : Std.HashMap Words Words
  funcs : List (Words × String)
  over : Std.HashSet String

def Placement.top (p : Placement) : Words → Words := fun n => p.tops.getD n n

def Placement.group (p : Placement) (U : List (String × List Nat)) (Mn : List (String × Nat)) : Grouping :=
  less p.over (halpinIn U Mn p.funcs p.top)

/-- The placement that follows these subtype pairs. Each set is computed once, not where a grouping asks it. -/
def placeAlong (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat)) (fts : List (String × List Words))
    (sps : List (Words × Words)) : Placement :=
  let tops : Std.HashMap Words Words := sps.foldl (fun m p => m.insert p.1 (topIn sps sps.length p.1)) {}
  let top := fun n => tops.getD n n
  let funcs := functionalTopsIn U top fts
  ⟨sps, tops, funcs, beyondIn w top (halpinIn U Mn funcs top) fts⟩

/-- placeAlong with the grouping's sets formed once. -/
def placeAlongFast (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat)) (fts : List (String × List Words))
    (sps : List (Words × Words)) : Placement :=
  let tops : Std.HashMap Words Words := sps.foldl (fun m p => m.insert p.1 (topIn sps sps.length p.1)) {}
  let top := fun n => tops.getD n n
  let funcs := functionalTopsIn U top fts
  let g := halpinQuick U Mn funcs top
  ⟨sps, tops, funcs, beyondIn w top g.ask fts⟩

@[csimp] theorem placeAlong_eq_placeAlongFast : @placeAlong = @placeAlongFast := by
  funext w U Mn fts sps
  simp only [placeAlong, placeAlongFast, halpinQuick_ask]

/-- The grouping of a placement with its sets formed once. -/
def Placement.quick (p : Placement) (U : List (String × List Nat)) (Mn : List (String × Nat)) : Quick :=
  let g := halpinQuick U Mn p.funcs p.top
  ⟨less p.over g.ask⟩

theorem Placement.quick_ask (p : Placement) (U : List (String × List Nat)) (Mn : List (String × Nat)) :
    (p.quick U Mn).ask = p.group U Mn := by
  simp only [Placement.quick, Placement.group, halpinQuick_ask]

/-- The placement of the fact types, by the pairs that keep every table within the width where subtypes can. -/
def place (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat)) (fts : List (String × List Words))
    (kept sps : List (Words × Words)) : Placement :=
  let p := placeAlong w U Mn fts sps
  if p.over.isEmpty then p
  else placeAlong w U Mn fts (narrowed w kept sps (halpinIn U Mn p.funcs p.top) fts)

/-- place with the grouping's sets formed once. -/
def placeFast (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat)) (fts : List (String × List Words))
    (kept sps : List (Words × Words)) : Placement :=
  let p := placeAlong w U Mn fts sps
  if p.over.isEmpty then p
  else
    let g := halpinQuick U Mn p.funcs p.top
    placeAlong w U Mn fts (narrowed w kept sps g.ask fts)

@[csimp] theorem place_eq_placeFast : @place = @placeFast := by
  funext w U Mn fts kept sps
  simp only [place, placeFast, halpinQuick_ask]

/-- No table is wider than the bound. -/
theorem place_width (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat))
    (fts : List (String × List Words)) (kept sps : List (Words × Words)) (T : Words) :
    let p := place w U Mn fts kept sps
    ((placedIn p.top (p.group U Mn) fts).filter (·.1 == T)).length ≤ w := by
  simp only [place]
  split <;> exact capped_width w _ (halpinIn U Mn _ _) fts T

/-- The pairs a placement follows are pairs it was given, and those the readings say are absorbed are among them. -/
theorem place_parents (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat))
    (fts : List (String × List Words)) (kept sps : List (Words × Words)) (p : Words × Words) :
    (p ∈ (place w U Mn fts kept sps).parents → p ∈ sps) ∧
    (p ∈ sps → p ∈ kept → p ∈ (place w U Mn fts kept sps).parents) := by
  simp only [place]
  split
  · exact ⟨id, fun h _ => h⟩
  · exact ⟨narrowed_sub, narrowed_kept⟩

/-- Halpin's default keeps rules 1 and 2. -/
theorem halpin_admissible (objs : List Verbalization.Obj) : Admissible objs (halpinGrouping objs) where
  onFunctional k ns j h := halpinIn_functional _ _ _ _ k ns j h
  manyToOne k ns j hl hj hu := halpinIn_manyToOne _ _ _ _ k ns j hl hj hu

/-! ### Cells -/

/-- A table of the map: an object type's table, keyed on its identifier, a column for each fact type grouped into it;
or a fact type's separate table. -/
inductive Table where
  | object (t : Words)
  | own (k : String)
deriving DecidableEq, Repr

/-- The key of a fact type's separate table: the roles of the first uniqueness the schema holds on it whose roles are
all among its n, none where it holds none. -/
def ownKey (U : List (String × List Nat)) (k : String) (n : Nat) : Option (List Nat) :=
  (U.find? fun u => u.1 == k && !u.2.isEmpty && u.2.all (· < n)).map (·.2)

theorem ownKey_spec {U : List (String × List Nat)} {k : String} {n : Nat} {ks : List Nat}
    (h : ownKey U k n = some ks) : (k, ks) ∈ U ∧ ∀ i ∈ ks, i < n := by
  unfold ownKey at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hu
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hk, -⟩, hl⟩ := hp
  refine ⟨?_, hl⟩
  have hm := List.mem_of_find?_eq_some hu
  rwa [← hk]

/-- A fact's cell: its table and the values keying it there. Grouped on a role, the table of the top of that role's
noun, keyed by the fact's value at the role; otherwise its fact type's separate table, keyed by its values at the
table's key, or by all its values where the table has none. None where its fact type is not declared, or the fact does
not have as many values as the reading has nouns. -/
def cellOf (objs : List Verbalization.Obj) (g : Grouping) (f : Fact) : Option (Table × List String) :=
  match readingOf objs f.1 with
  | none => none
  | some r =>
    if f.2.length = (Join.nounsOf r).length then
      match g f.1 (Join.nounsOf r) with
      | some j =>
        match (Join.nounsOf r)[j]?, f.2[j]? with
        | some n, some e => some (.object (topOf objs n), [e])
        | _, _ => none
      | none =>
        match ownKey (schemaOf objs).ucs f.1 (Join.nounsOf r).length with
        | some ks => some (.own f.1, ks.filterMap (f.2[·]?))
        | none => some (.own f.1, f.2)
    else none

theorem cellOf_spec {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {c : Table × List String}
    (h : cellOf objs g f = some c) :
    ∃ r, readingOf objs f.1 = some r ∧ f.2.length = (Join.nounsOf r).length ∧
      ((∃ j n e, g f.1 (Join.nounsOf r) = some j ∧ (Join.nounsOf r)[j]? = some n ∧ f.2[j]? = some e ∧
          c = (.object (topOf objs n), [e])) ∨
        (g f.1 (Join.nounsOf r) = none ∧
          ((∃ ks, ownKey (schemaOf objs).ucs f.1 (Join.nounsOf r).length = some ks ∧
              c = (.own f.1, ks.filterMap (f.2[·]?))) ∨
            (ownKey (schemaOf objs).ucs f.1 (Join.nounsOf r).length = none ∧ c = (.own f.1, f.2))))) := by
  unfold cellOf at h
  cases hr : readingOf objs f.1 with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hl : f.2.length = (Join.nounsOf r).length
    · simp only [hl, ↓reduceIte] at h
      refine ⟨r, rfl, hl, ?_⟩
      cases hg : g f.1 (Join.nounsOf r) with
      | some j =>
        simp only [hg] at h
        cases hn : (Join.nounsOf r)[j]? with
        | none => simp [hn] at h
        | some n =>
          cases he : f.2[j]? with
          | none => simp [hn, he] at h
          | some e =>
            simp only [hn, he, Option.some.injEq] at h
            exact Or.inl ⟨j, n, e, rfl, hn, he, h.symm⟩
      | none =>
        simp only [hg] at h
        cases hk : ownKey (schemaOf objs).ucs f.1 (Join.nounsOf r).length with
        | some ks =>
          simp only [hk, Option.some.injEq] at h
          exact Or.inr ⟨rfl, Or.inl ⟨ks, rfl, h.symm⟩⟩
        | none =>
          simp only [hk, Option.some.injEq] at h
          exact Or.inr ⟨rfl, Or.inr ⟨rfl, h.symm⟩⟩
    · simp [hl] at h

/-- A fact has a cell only where its fact type is declared and it has as many values as the reading has nouns. -/
theorem cellOf_some {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {c : Table × List String}
    (h : cellOf objs g f = some c) :
    ∃ prim ∈ declared objs, ftKey objs prim = some f.1 ∧ f.2.length = (Join.nounsOf prim).length := by
  obtain ⟨r, hr, hl, -⟩ := cellOf_spec h
  exact ⟨r, (readingOf_some hr).1, (readingOf_some hr).2, hl⟩

/-- Under a grouping that keeps the rules, every fact of a declared fact type with as many values as the reading has
nouns has a cell. -/
theorem cellOf_isSome {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {prim : BReading}
    (hp : prim ∈ declared objs) {f : Fact} (hk : ftKey objs prim = some f.1)
    (hl : f.2.length = (Join.nounsOf prim).length) : (cellOf objs g f).isSome = true := by
  unfold cellOf
  rw [readingOf_of hp hk]
  simp only [hl, ↓reduceIte]
  cases hg' : g f.1 (Join.nounsOf prim) with
  | some j =>
    have hf := hg.onFunctional _ _ _ hg'
    simp only [functional, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hj : j < (Join.nounsOf prim).length := hf.1
    have hj' : j < f.2.length := hl ▸ hj
    simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
  | none =>
    simp only
    cases ownKey (schemaOf objs).ucs f.1 (Join.nounsOf prim).length <;> rfl

/-- A population of declared fact types is typed on the readings' signature exactly where each of its facts has a cell:
the map stores the typed population whole, and a fact with no cell is one its fact type's reading does not type. -/
theorem typedOn_iff_cells {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {M : List Fact}
    (hM : ∀ f ∈ M, ∃ prim ∈ declared objs, ftKey objs prim = some f.1) :
    TypedOn (signatureOf objs) M ↔ ∀ f ∈ M, (cellOf objs g f).isSome = true := by
  constructor
  · intro h f hf
    obtain ⟨prim, hp, hk⟩ := hM f hf
    have hs : sigOf (signatureOf objs) f.1 = some ⟨f.1, Join.nounsOf prim⟩ := by
      rw [sigOf_signatureOf, readingOf_of hp hk]; rfl
    exact cellOf_isSome hg hp hk (h f hf _ hs)
  · intro h f hf ft hft
    rw [sigOf_signatureOf] at hft
    cases hr : readingOf objs f.1 with
    | none => rw [hr] at hft; cases hft
    | some r =>
      rw [hr] at hft
      cases hft
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h f hf)
      obtain ⟨prim, -, hk, hl⟩ := cellOf_some hc
      rw [← (ftKey_some hk).2 r (readingOf_some hr).2] at hl
      exact hl

/-- Rule 2 kept: under a grouping that keeps the rules, a fact of a unary, or of a binary with one functional role, is
in the cell of its value at that role, the entity, in the table of the top of that role's noun. -/
theorem cellOf_functional {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {prim : BReading}
    (hp : prim ∈ declared objs) {f : Fact} (hk : ftKey objs prim = some f.1)
    (hl : f.2.length = (Join.nounsOf prim).length) (h2 : (Join.nounsOf prim).length ≤ 2) {j : Nat}
    (hj : functional (schemaOf objs).ucs f.1 (Join.nounsOf prim) j = true)
    (hu : ∀ i, functional (schemaOf objs).ucs f.1 (Join.nounsOf prim) i = true → i = j) :
    ∃ n e, (Join.nounsOf prim)[j]? = some n ∧ f.2[j]? = some e ∧
      cellOf objs g f = some (.object (topOf objs n), [e]) := by
  have hg' := hg.manyToOne _ _ _ h2 hj hu
  have hjl : j < (Join.nounsOf prim).length := by
    simp only [functional, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.1
  have hjf : j < f.2.length := hl ▸ hjl
  refine ⟨(Join.nounsOf prim)[j], f.2[j], List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjf, ?_⟩
  unfold cellOf
  rw [readingOf_of hp hk]
  simp [hl, hg', List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjf]

/-- A cell of an object type's table is keyed by one entity: the fact's value at the role its fact type is grouped
on, in the table of the top of that role's noun. -/
theorem cellOf_object {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {t : Words} {ks : List String}
    (h : cellOf objs g f = some (.object t, ks)) :
    ∃ prim j n e, prim ∈ declared objs ∧ ftKey objs prim = some f.1 ∧ g f.1 (Join.nounsOf prim) = some j ∧
      (Join.nounsOf prim)[j]? = some n ∧ t = topOf objs n ∧ f.2[j]? = some e ∧ ks = [e] := by
  obtain ⟨r, hr, -, hc⟩ := cellOf_spec h
  rcases hc with ⟨j, n, e, hg, hn, he, hc⟩ | ⟨-, ⟨ks', -, hc⟩ | ⟨-, hc⟩⟩
  · simp only [Prod.mk.injEq, Table.object.injEq] at hc
    exact ⟨r, j, n, e, (readingOf_some hr).1, (readingOf_some hr).2, hg, hn, hc.1, he, hc.2⟩
  · simp at hc
  · simp at hc

/-- The store the map makes of a population: each cell of a fact the population holds, once, with the facts whose
cell it is. -/
def cellsOf (objs : List Verbalization.Obj) (g : Grouping) (M : List Fact) :
    List ((Table × List String) × List Fact) :=
  (M.filterMap (cellOf objs g)).eraseDups.map fun c => (c, M.filter fun f => decide (cellOf objs g f = some c))

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  have key : ∀ (l acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    intro l
    induction l with
    | nil =>
      intro acc h
      simp only [List.eraseDupsBy.loop, List.Nodup, List.pairwise_reverse]
      exact h.imp fun hne e => hne e.symm
    | cons x xs ih =>
      intro acc h
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc h
      · next hn =>
        apply ih
        refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
        have : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x, hm, beq_self_eq_true x⟩
        simp_all
  simpa [List.eraseDups, List.eraseDupsBy] using key l [] List.nodup_nil

/-- The store holds each cell once. -/
theorem cells_nodup (objs : List Verbalization.Obj) (g : Grouping) (M : List Fact) :
    ((cellsOf objs g M).map (·.1)).Nodup := by
  simpa [cellsOf, List.map_map, Function.comp_def] using nodup_eraseDups (M.filterMap (cellOf objs g))

theorem mem_cellsOf {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact}
    {x : (Table × List String) × List Fact} :
    x ∈ cellsOf objs g M ↔
      (∃ f ∈ M, cellOf objs g f = some x.1) ∧ x.2 = M.filter fun f => decide (cellOf objs g f = some x.1) := by
  obtain ⟨c, fs⟩ := x
  simp only [cellsOf, List.mem_map, List.mem_eraseDups, List.mem_filterMap, Prod.mk.injEq]
  constructor
  · rintro ⟨c', ⟨f, hf, hc⟩, rfl, rfl⟩
    exact ⟨⟨f, hf, hc⟩, rfl⟩
  · rintro ⟨⟨f, hf, hc⟩, hfs⟩
    exact ⟨c, ⟨f, hf, hc⟩, rfl, hfs.symm⟩

/-- A cell holds facts of the population alone, each one whose cell it is. -/
theorem of_cell {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact}
    {x : (Table × List String) × List Fact} (hx : x ∈ cellsOf objs g M) {f : Fact} (hf : f ∈ x.2) :
    f ∈ M ∧ cellOf objs g f = some x.1 := by
  obtain ⟨-, he⟩ := mem_cellsOf.mp hx
  rw [he] at hf
  simpa using hf

/-- Every fact of the population that has a cell is in the store, in that cell. -/
theorem mem_cell {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact} {f : Fact} (hf : f ∈ M)
    {c : Table × List String} (hc : cellOf objs g f = some c) : ∃ x ∈ cellsOf objs g M, x.1 = c ∧ f ∈ x.2 :=
  ⟨(c, M.filter fun f => decide (cellOf objs g f = some c)), mem_cellsOf.mpr ⟨⟨f, hf, hc⟩, rfl⟩, rfl,
    by simpa using ⟨hf, hc⟩⟩

/-- A fact is in one cell of the store. -/
theorem one_cell {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact}
    {x y : (Table × List String) × List Fact} (hx : x ∈ cellsOf objs g M) (hy : y ∈ cellsOf objs g M) {f : Fact}
    (hfx : f ∈ x.2) (hfy : f ∈ y.2) : x = y := by
  have e1 : x.1 = y.1 := Option.some.inj ((of_cell hx hfx).2.symm.trans (of_cell hy hfy).2)
  obtain ⟨-, ex⟩ := mem_cellsOf.mp hx
  obtain ⟨-, ey⟩ := mem_cellsOf.mp hy
  exact Prod.ext e1 (by rw [ex, ey, e1])

/-! ### A cell is a row -/

/-- Two facts of a fact type that agree at every role of a uniqueness it holds are one fact. -/
theorem uc_unique_ks {P : List Fact} {ft : String} {ks : List Nat} (hu : (ucSpec P ft ks).isEmpty = true)
    {x y : List String} (hx : x ∈ ofType P ft) (hy : y ∈ ofType P ft)
    (he : ∀ i ∈ ks, (x[i]?).isSome = true ∧ x[i]? = y[i]?) : x = y := by
  by_cases hne : x = y
  · exact hne
  · have : (x, y) ∈ ucSpec P ft ks := by
      simp only [ucSpec, List.mem_filter, List.mem_flatMap, List.mem_map]
      refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
      simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
        true_and]
      exact he
    simp [List.isEmpty_iff] at hu
    rw [hu] at this
    simp at this

/-- Over a population that validates, every uniqueness the schema holds is empty of violations. -/
theorem uc_of_valid_ks {S : CSchema} {M : List Fact} {u : String × List Nat} (hv : validSpec S M = true)
    (h : u ∈ S.ucs) : (ucSpec M u.1 u.2).isEmpty = true := by
  unfold validSpec at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact hv.1.1.1.1 _ h

theorem filterMap_getElem_eq {l l' : List String} :
    ∀ {ks : List Nat}, (∀ i ∈ ks, i < l.length) → (∀ i ∈ ks, i < l'.length) →
      ks.filterMap (l[·]?) = ks.filterMap (l'[·]?) → ∀ i ∈ ks, (l[i]?).isSome = true ∧ l[i]? = l'[i]?
  | [], _, _, _ => by simp
  | i :: is, h1, h2, he => by
    have hi1 := h1 i List.mem_cons_self
    have hi2 := h2 i List.mem_cons_self
    rw [List.filterMap_cons_some (List.getElem?_eq_getElem hi1),
      List.filterMap_cons_some (List.getElem?_eq_getElem hi2)] at he
    obtain ⟨hh, ht⟩ := List.cons.inj he
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, hh]
    · exact filterMap_getElem_eq (fun i hi => h1 i (List.mem_cons_of_mem _ hi))
        (fun i hi => h2 i (List.mem_cons_of_mem _ hi)) ht j hj

/-- Over a population that validates, a cell holds at most one fact of each fact type: it is one row, each fact type a
column whose value depends on the key. -/
theorem cell_row {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {M : List Fact}
    (hv : validSpec (schemaOf objs) M = true) {x : (Table × List String) × List Fact} (hx : x ∈ cellsOf objs g M)
    {f f' : Fact} (hf : f ∈ x.2) (hf' : f' ∈ x.2) (he : f.1 = f'.1) : f = f' := by
  obtain ⟨hfM, hfc⟩ := of_cell hx hf
  obtain ⟨hfM', hfc'⟩ := of_cell hx hf'
  obtain ⟨k, vs⟩ := f
  obtain ⟨k', vs'⟩ := f'
  simp only at he
  subst he
  obtain ⟨r, hr, hl, hcase⟩ := cellOf_spec hfc
  obtain ⟨r', hr', hl', hcase'⟩ := cellOf_spec hfc'
  simp only at hr hr' hl hl' hcase hcase'
  rw [hr] at hr'
  cases hr'
  suffices vs = vs' by rw [this]
  rcases hcase with ⟨j, n, e, hgj, hn, hej, hxc⟩ | ⟨hgn, hown⟩
  · rcases hcase' with ⟨j', n', e', hgj', hn', hej', hxc'⟩ | ⟨hgn', -⟩
    · rw [hgj] at hgj'
      cases hgj'
      rw [hxc] at hxc'
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hxc'
      have hee : e = e' := hxc'.2
      subst hee
      have hfun := hg.onFunctional _ _ _ hgj
      simp only [functional, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.contains_iff_mem] at hfun
      rcases hfun.2 with h1 | hu
      · have hj0 : j = 0 := by omega
        subst hj0
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h1)
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (hl'.trans h1)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hej hej'
        rw [hej, hej']
      · exact uc_unique (uc_of_valid_at hv hu) (mem_ofType_of hfM) (mem_ofType_of hfM') (by simp [hej])
          (by rw [hej, hej'])
    · rw [hgj] at hgn'
      cases hgn'
  · rcases hcase' with ⟨j', -, -, hgj', -⟩ | ⟨-, hown'⟩
    · rw [hgn] at hgj'
      cases hgj'
    · rcases hown with ⟨ks, hks, hxc⟩ | ⟨hkn, hxc⟩ <;> rcases hown' with ⟨ks', hks', hxc'⟩ | ⟨hkn', hxc'⟩
      · rw [hks] at hks'
        cases hks'
        rw [hxc] at hxc'
        simp only [Prod.mk.injEq, true_and] at hxc'
        obtain ⟨hku, hkl⟩ := ownKey_spec hks
        exact uc_unique_ks (uc_of_valid_ks hv hku) (mem_ofType_of hfM) (mem_ofType_of hfM')
          (filterMap_getElem_eq (fun i hi => hl ▸ hkl i hi) (fun i hi => hl' ▸ hkl i hi) hxc')
      · rw [hks] at hkn'
        cases hkn'
      · rw [hkn] at hks'
        cases hks'
      · rw [hxc] at hxc'
        simp only [Prod.mk.injEq, true_and] at hxc'
        exact hxc'

/-! ### The map's foreign keys are the view hierarchy's child relation -/

/-- A binary fact type grouped on a role gives the table of that role's player a column for the other's: a reference to
it where it is an entity type, the map's foreign key. The column is the view hierarchy's child relation, from the
grouped role's noun to the other's. -/
theorem key_child {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g) {prim : BReading}
    {k : String} (hk : ftKey objs prim = some k) {a b : Words} (hn : Join.nounsOf prim = [a, b]) {j : Nat}
    (hj : g k [a, b] = some j) : ∃ c d, [a, b] = atRole j c d ∧ childOfR objs c d = true := by
  have hf := hg.onFunctional _ _ _ hj
  have h2 : (([a, b] : List Words).length == 1) = false := rfl
  simp only [functional, h2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hf
  obtain ⟨c, d, hcd⟩ := uc_functional objs hf.2
  obtain ⟨prim', hk', hn'⟩ := functional_nouns objs hcd
  have hp := (ftKey_some hk).2 prim' hk'
  subst hp
  exact ⟨c, d, hn.symm.trans hn', List.any_eq_true.mpr ⟨_, hcd, by simp⟩⟩

/-! ### Step 3. Reference tables for independent object types -/

/-- Names of the object tables containing a column allocated by the grouping, in the spelling used by SQL. -/
def groupedNamesIn (top : Words → Words) (g : Grouping) (fts : List (String × List Words)) : List String :=
  fts.filterMap fun (k, ns) => (g k ns).bind fun j => ns[j]?.map fun n => String.join (top n)

/-- Apply the identification paths before allocating tables. A role grouped under a subtype's inherited
identifier already supplies its top's table. A fact type bearing the object's name, in particular a named
objectification, retains its own identification scheme. The independent types come from declarations. -/
def independentIn (top : Words → Words) (g : Grouping) (fts : List (String × List Words))
    (types : List Words) : List Words :=
  if types.isEmpty then [] else
  let taken := groupedNamesIn top g fts ++ fts.map Prod.fst
  ((types.map top).filter fun n => !taken.contains (String.join n)).eraseDups

theorem mem_independentIn {top : Words → Words} {g : Grouping} {fts : List (String × List Words)}
    {types : List Words} {t : Words} :
    t ∈ independentIn top g fts types ↔
      t ∈ types.map top ∧ String.join t ∉ groupedNamesIn top g fts ∧ String.join t ∉ fts.map Prod.fst := by
  cases types <;> simp [independentIn, not_or]

theorem independentIn_nodup (top : Words → Words) (g : Grouping) (fts : List (String × List Words))
    (types : List Words) : (independentIn top g fts types).Nodup := by
  unfold independentIn
  split
  · exact List.nodup_nil
  · exact nodup_eraseDups _

/-- Step 3 cannot duplicate a table that receives a grouped column. -/
theorem independentIn_no_group {top : Words → Words} {g : Grouping} {fts : List (String × List Words)}
    {types : List Words} {t : Words} (h : t ∈ independentIn top g fts types)
    {k : String} {ns : List Words} (hk : (k, ns) ∈ fts) {j : Nat} {n : Words}
    (hg : g k ns = some j) (hn : ns[j]? = some n) : String.join (top n) ≠ String.join t := by
  intro he
  exact (mem_independentIn.mp h).2.1
    (List.mem_filterMap.mpr ⟨(k, ns), hk, by simp [hg, hn, he]⟩)

/-- The reference table contains only identifiers. No ordinary fact cell belongs to it. -/
theorem independentIn_no_cell {objs : List Verbalization.Obj} {g : Grouping} {types : List Words} {t : Words}
    (h : t ∈ independentIn (topOf objs) g (factTypesOf objs) types) (f : Fact) (ks : List String) :
    cellOf objs g f ≠ some (.object t, ks) := by
  intro hc
  obtain ⟨r, j, n, _, hr, hk, hg, hn, rfl, _⟩ := cellOf_object hc
  have hf : (f.1, Join.nounsOf r) ∈ factTypesOf objs :=
    List.mem_filterMap.mpr ⟨r, hr, by simp [hk]⟩
  exact independentIn_no_group h hf hg hn rfl

/-- Any admissible grouping gives a declared independent type a reference table if its top plays no
functional role and the name is free. This includes roles inherited from absorbed subtypes. -/
theorem independentIn_of_no_functional {objs : List Verbalization.Obj} {g : Grouping} (hg : Admissible objs g)
    {types : List Words} {t : Words} (ht : t ∈ types)
    (hname : String.join (topOf objs t) ∉ (factTypesOf objs).map Prod.fst)
    (hn : ∀ k ns, (k, ns) ∈ factTypesOf objs → ∀ j n, ns[j]? = some n →
      functional (schemaOf objs).ucs k ns j = true → String.join (topOf objs n) ≠ String.join (topOf objs t)) :
    topOf objs t ∈ independentIn (topOf objs) g (factTypesOf objs) types := by
  refine mem_independentIn.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, ?_, hname⟩
  intro h
  obtain ⟨⟨k, ns⟩, hk, hj⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj, hm⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨n, hn', he⟩ := Option.map_eq_some_iff.mp hm
  exact hn k ns hk j n hn' (hg.onFunctional k ns j hj) he

end Core
