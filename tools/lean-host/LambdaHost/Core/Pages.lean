import LambdaHost.Core.Rebuild
/-
THE PAGES OF AN APP, AND WHERE THEY BEGIN. The map stores a fact type once, under the role that keys it, and the facts
of an instance in any other role are found from there: a customer's orders stand in the Order table. Theorem 2 of the
paper gives an instance a control for each fact type it plays a role in, so each such role has pages of its own. They
begin at that role's player and go on through the other roles, and are named as the metamodel names the role, by the
fact type and the role's number: /OrderWasPlacedByCustomer.2/acme lists the orders acme placed. A role an instance
plays is on its own row, leads to its fact type's own pages, or has pages of its own (every_role).

A unary fact type and a subtype that a supertype's table holds divide a list and have no table of their own. Each has a
page that is the list held to some of its entries (parts), and the list leads to it (branches).

An instance also leads to the list of a fact type that a person enters facts of while that list is empty, as its first
fact is entered there. It leads only to the lists of the object types that it is an instance of (Listing).

The representation an app starts with is Corollary 3's: the collections no other collection leads to (edges, starts).
Types on a cycle of the child relation have no such beginning. Those that only a cycle reaches are starting points too,
so every collection is one or is led to from one (starts_lead).
-/
namespace Core.Bootstrap
open Verbalization (Words)

/-- A fact type read from a role by which the map does not already lead to it, or, with no columns, a list held to some
of its entries. -/
structure Turned where
  /-- the pages' name: the fact type's own table name with the role's number -/
  name : String
  fact : String
  /-- the fact type's own table name, under which a grant names it -/
  own : String
  /-- the table of the role's player -/
  player : String
  /-- the object type whose table holds the fact, where it has none of its own -/
  holder : Option String
  /-- the roles' columns, that role's first -/
  columns : List String
  /-- the same columns in the order of the reading -/
  inOrder : List String
  /-- the roles, counted from 0, in the order of the columns -/
  roles : List Nat := []
  /-- the facts under those columns -/
  source : String
  /-- the condition that finds an instance's facts, and their table -/
  witness : String

/-- The item tables of a map, each keyed by its instances alone. -/
def items (tabs : Tables) : Std.HashSet String :=
  Std.HashSet.ofList (tabs.filterMap fun (t, cs, ks) => if cs.head? == some t && ks == [t] then some t else none)

/-- The table of the object type that plays role i. -/
def Mapping.player (m : Mapping) (ns : List Words) (i : Nat) : String := String.join (m.top (ns.getD i []))

/-- The role the map already reads a fact type from: the one it is grouped on, or the first of its own table. -/
def Mapping.home (m : Mapping) (k : String) (ns : List Words) : Nat := (m.group k ns).getD 0

/-- One fact type read from role i. -/
def Mapping.turn (m : Mapping) (k : String) (ns : List Words) (p : Sql.Projection) (i : Nat) : Turned :=
  let col := fun j => p.columns.getD j ""
  let name := Sql.ownCol ns
  let order := List.range ns.length
  let roles := i :: order.filter (· != i)
  { name := s!"{m.own k}.{i + 1}", fact := k, own := m.own k, player := m.player ns i
    holder := (m.group k ns).map (m.player ns)
    columns := roles.map name, inOrder := order.map name, roles
    source := "(" ++ p.selectCols (roles.map fun j => s!"{col j} AS {Sql.quote (name j)}") ++ ")"
    witness := p.selectCols ["1"] (some (col i)) }

/-- The memberships kept of an object type and its subtypes, ⟨the column of the instance, the rows⟩, by the supertypes
that links gives each type. Every one is of the type that every instance is of. -/
def Mapping.keptOf (m : Mapping) (fts : List (String × List Words)) (up : Membership.Links) (n : Words) :
    Option (String × String) := do
  let ns ← keptPlayers m.group fts
  let types := (Membership.below up (" ".intercalate n)).map fun s => "'" ++ s.replace "'" "''" ++ "'"
  return (Sql.quote (Sql.ownCol ns 0), s!"{Sql.quote (m.own kept)} WHERE " ++
    if n == Join.instanceNoun then "TRUE" else s!"{Sql.quote (Sql.ownCol ns 1)} IN ({Sql.commas types})")

/-- The condition that some of these memberships is of the instance asked for. -/
def isKept (rows : String × String) : String := s!"EXISTS (SELECT 1 FROM {rows.2} AND {rows.1} = ?1)"

/-- The declared subtype pairs but those below the type that every instance is of, which divide nothing. -/
def Mapping.kinds (m : Mapping) : List (Words × Words) := m.links.filter (·.2 != Join.instanceNoun)

/-- The values in the roles that a value type with the table t plays in facts that are not on the value's own row. -/
def Mapping.playedIn (m : Mapping) (fts : List (String × List Words)) (t : String) : List String :=
  fts.flatMap fun (k, ns) => (List.range ns.length).filterMap fun i => do
    guard (m.player ns i == t && m.group k ns != some i)
    let p ← Sql.projectionIn m.top m.own m.group k ns
    return p.selectCols [← p.columns[i]?]

/-- What playedIn asks of every fact type: each role with the table of its player and the select of its values. -/
def Mapping.asked (m : Mapping) (fts : List (String × List Words)) : List (String × String) :=
  fts.flatMap fun (k, ns) => (List.range ns.length).filterMap fun i => do
    guard (m.group k ns != some i)
    let p ← Sql.projectionIn m.top m.own m.group k ns
    return (m.player ns i, p.selectCols [← p.columns[i]?])

theorem Mapping.playedIn_eq (m : Mapping) (fts : List (String × List Words)) (t : String) :
    m.playedIn fts t = ((byKey Prod.fst (m.asked fts)).getD t []).map Prod.snd := by
  rw [byKey_get]
  simp only [Mapping.playedIn, Mapping.asked, List.filter_flatMap, List.map_flatMap]
  congr 1
  funext ⟨k, ns⟩
  rw [List.filter_filterMap, List.map_filterMap]
  congr 1
  funext i
  cases h : m.player ns i == t <;> cases h' : m.group k ns != some i <;>
    cases hp : Sql.projectionIn m.top m.own m.group k ns with
    | none => simp
    | some p => cases hc : p.columns[i]? <;>
        simp_all [guard, failure, Option.filter, bind, pure, Alternative.failure]

/-- The object types with a table, each with a select that gives all its instances. An instance has a row in the table
where a fact is stored on it, or where the type is independent. One known only from the facts of other tables, or whose
row is in the table of a subtype, is kept as an instance of its type; one of a value type, which is not kept, is found
in the roles it plays. -/
def Mapping.wide (m : Mapping) (fts : List (String × List Words)) (up : Membership.Links) : List (String × String) :=
  let paged := items m.tables
  let types := eraseDupsH ((m.links.map Prod.snd ++ fts.flatMap Prod.snd).filter fun n => paged.contains (String.join n))
  types.filterMap fun n => do
    let t := String.join n
    let known := if m.values.contains n then m.playedIn fts t else
      (m.keptOf fts up n).toList.map fun (one, rows) => s!"SELECT {one} FROM {rows}"
    guard (!known.isEmpty)
    return (t, s!"(SELECT {Sql.quote t} FROM {Sql.quote t} UNION {" UNION ".intercalate known})")

/-- wide, the roles that a value type plays found by its table. -/
def Mapping.wideFast (m : Mapping) (fts : List (String × List Words)) (up : Membership.Links) : List (String × String) :=
  let paged := items m.tables
  let types := eraseDupsH ((m.links.map Prod.snd ++ fts.flatMap Prod.snd).filter fun n => paged.contains (String.join n))
  let asked := byKey Prod.fst (m.asked fts)
  let values := Std.HashSet.ofList m.values
  types.filterMap fun n => do
    let t := String.join n
    let known := if values.contains n then (asked.getD t []).map Prod.snd else
      (m.keptOf fts up n).toList.map fun (one, rows) => s!"SELECT {one} FROM {rows}"
    guard (!known.isEmpty)
    return (t, s!"(SELECT {Sql.quote t} FROM {Sql.quote t} UNION {" UNION ".intercalate known})")

@[csimp] theorem Mapping.wide_eq_wideFast : @Mapping.wide = @Mapping.wideFast := by
  funext m fts up
  simp only [Mapping.wide, Mapping.wideFast, Mapping.playedIn_eq, Std.HashSet.contains_ofList]

/-- The lists that are another's held to some of its entries: the instances a unary fact type holds of, where a column of
their table says it, and those of an object type that the map files in a supertype's table and that has none of its own,
as one that objectifies a fact type has. Where the readings say who the instances of such a type are, `Each Large Order
is an Order that …`, they are those of the fact type that says it (InFull.memberObjs), and else the ones kept under it.
The source is the condition on that table. -/
def Mapping.parts (m : Mapping) (fts : List (String × List Words)) : List Turned :=
  let paged := items m.tables
  let part := fun (name fact own t source : String) =>
    ({ name, fact, own, player := t, holder := some t, columns := [], inOrder := [], source, witness := "" } : Turned)
  let holding := fts.filterMap fun (k, ns) => do
    guard (ns.length == 1 && paged.contains (m.player ns 0))
    let p ← Sql.projectionIn m.top m.own m.group k ns
    let (_, c) ← p.group
    return part (m.own k) k (m.own k) (m.player ns 0) s!"{c} IS NOT NULL"
  let tables := Std.HashSet.ofList (m.tables.map Prod.fst)
  let up := Membership.linksOf m.links
  let said : Std.HashMap String String := fts.foldl (fun h (k, ns) => Option.getD (dflt := h) do
    let [b, n] := ns | none
    guard (k == String.join b ++ "Is" ++ String.join n && (Membership.above up (" ".intercalate n)).contains (" ".intercalate b))
    let p ← Sql.projectionIn m.top m.own m.group k ns
    return h.insert (" ".intercalate n) (p.selectCols [← p.columns.head?])) {}
  let under := (m.links.map Prod.fst).eraseDups.filterMap fun n => do
    let name := " ".intercalate n
    let members ← said[name]?.or ((m.keptOf fts up n).map fun (one, rows) => s!"SELECT {one} FROM {rows}")
    let t := String.join (m.top n)
    guard (String.join n != t && paged.contains t && !tables.contains (String.join n))
    return part (String.join n) instances name t s!"{Sql.quote t} IN ({members})"
  holding ++ under

/-- Each fact type of two roles or more, read from each role that an instance with a page plays and the map does not
already read it from, and the lists that are part of another. -/
def Mapping.turned (m : Mapping) (fts : List (String × List Words)) : List Turned :=
  let paged := items m.tables
  (fts.flatMap fun (k, ns) => if ns.length < 2 then [] else
    match Sql.projectionIn m.top m.own m.group k ns with
    | none => []
    | some p => ((List.range ns.length).filter fun i => i != m.home k ns && paged.contains (m.player ns i)).map
        (m.turn k ns p)) ++ m.parts fts

/-- A list of the facts that an instance plays a role in. Where a person enters them, the instance leads to the list
while it is empty too. -/
structure Listing where
  /-- the list's page -/
  name : String
  /-- the table of the role's player -/
  player : String
  /-- the condition under which an instance leads to the list -/
  leads : String
  /-- a row with no value where the instance may enter a fact, so that its list is there before it has one -/
  empty : Option String

/-- The list named name of the facts of k that an instance plays role n in, found by witness. A type with a table, one of
paged, has the instances that whole gives. One without is found in the facts alone, so its list has one. -/
def Mapping.listing (m : Mapping) (fts : List (String × List Words)) (up : Membership.Links)
    (whole : String → String) (takes paged : Std.HashSet String) (k name : String) (n : Words) (witness : String) : Listing :=
  let t := String.join (m.top n)
  let has := s!" WHERE EXISTS ({witness})"
  if !(takes.contains k && paged.contains t) then ⟨name, t, has, none⟩
  else if String.join n == t then ⟨name, t, "", some s!"SELECT '' FROM {whole t} WHERE {Sql.quote t} = ?1"⟩
  else match (m.keptOf fts up n).map isKept with
    | some kept => ⟨name, t, s!"{has} OR {kept}", some s!"SELECT '' WHERE {kept}"⟩
    | none => ⟨name, t, has, none⟩

/-- The tables an app is browsed by: the map's own, and each fact type read from its other roles. -/
def Mapping.pages (m : Mapping) (fts : List (String × List Words)) : Tables :=
  m.tables ++ (m.turned fts).map fun c => (c.name, c.columns, c.columns)

/-- What an object type's list is divided into, ⟨its page, the unary fact type or the subtype, the page of that⟩: each
unary fact type that the type plays and each subtype right below it. An object type is listed under its own name. -/
def Mapping.branches (m : Mapping) (fts : List (String × List Words)) : List (String × String × String) :=
  let paged := Std.HashSet.ofList ((m.pages fts).map Prod.fst)
  (fts.filterMap fun (k, ns) =>
    if ns.length == 1 && paged.contains (m.own k) then some (String.join (ns.getD 0 []), k, m.own k) else none) ++
  m.kinds.filterMap fun (a, b) =>
    if paged.contains (String.join a) && paged.contains (String.join b) then
      some (String.join b, " ".intercalate a, String.join a) else none

/-- Every role that an instance with a page plays in a fact type the map stores leads somewhere: the map reads the
fact type from it, or it has pages of its own. -/
theorem every_role (m : Mapping) (fts : List (String × List Words)) {k : String} {ns : List Words}
    (h : (k, ns) ∈ fts) (two : 2 ≤ ns.length) {p : Sql.Projection}
    (hp : Sql.projectionIn m.top m.own m.group k ns = some p) {i : Nat} (hi : i < ns.length)
    (paged : (items m.tables).contains (m.player ns i) = true) :
    i = m.home k ns ∨
      ∃ c ∈ m.turned fts, c.fact = k ∧ c.player = m.player ns i ∧ c.name = s!"{m.own k}.{i + 1}" := by
  by_cases e : i = m.home k ns
  · exact .inl e
  refine .inr ⟨m.turn k ns p i, List.mem_append_left _ (List.mem_flatMap.mpr ⟨(k, ns), h, ?_⟩), rfl, rfl, rfl⟩
  have : ¬ ns.length < 2 := by omega
  simp only [this, ↓reduceIte, hp]
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [e, paged]⟩, rfl⟩

/-- Which collection another leads to, ⟨child, parent⟩: a type is a child of the one its table has a foreign key to,
and a fact type with a table of its own is a child of each type with pages that plays a role in it. -/
def Mapping.edges (m : Mapping) (fts : List (String × List Words)) : List (String × String) :=
  let paged := items m.tables
  fts.flatMap fun (k, ns) => match m.group k ns with
    | some j => (((List.range ns.length).filter fun i => i != j).map (m.player ns)).filterMap fun g =>
        if paged.contains g then some (m.player ns j, g) else none
    | none => ((List.range ns.length).map (m.player ns)).filterMap fun g =>
        if paged.contains g then some (m.own k, g) else none

/-- What the collections in s lead to in n rounds, stopping when a round finds no more. -/
def ledTo (es : List (String × String)) : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let s' := es.foldl (fun s e => if s.contains e.2 then s.insert e.1 else s) s
    if s'.size == s.size then s else ledTo es n s'

/-- Of the collections ts, those that no other leads to, and those that only a cycle does. -/
def starts (es : List (String × String)) (ts : List String) : List String :=
  let children := Std.HashSet.ofList (es.map Prod.fst)
  let top := ts.filter fun t => !children.contains t
  let led := ledTo es ts.length (Std.HashSet.ofList top)
  ts.filter fun t => !children.contains t || !led.contains t

/-- Reached from S by the links that lead from a parent to its children. -/
inductive Led (es : List (String × String)) (S : List String) : String → Prop
  | start {t : String} : t ∈ S → Led es S t
  | child {c g : String} : (c, g) ∈ es → Led es S g → Led es S c

theorem led_round (es : List (String × String)) (S : List String) :
    ∀ (xs : List (String × String)) (s : Std.HashSet String), (∀ e ∈ xs, e ∈ es) →
      (∀ t, s.contains t = true → Led es S t) →
      ∀ t, (xs.foldl (fun s e => if s.contains e.2 then s.insert e.1 else s) s).contains t = true → Led es S t
  | [], _, _, h => h
  | e :: xs, s, hx, h => by
    refine led_round es S xs _ (fun e' he => hx e' (List.mem_cons_of_mem _ he)) ?_
    intro t ht
    dsimp only at ht
    split at ht
    · rename_i hg
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with rfl | ht
      · exact .child (hx e List.mem_cons_self) (h _ hg)
      · exact h t ht
    · exact h t ht

theorem ledTo_sound (es : List (String × String)) (S : List String) :
    ∀ (n : Nat) (s : Std.HashSet String), (∀ t, s.contains t = true → Led es S t) →
      ∀ t, (ledTo es n s).contains t = true → Led es S t
  | 0, _, h => h
  | n + 1, s, h => by
    unfold ledTo
    dsimp only
    split
    · exact h
    · exact ledTo_sound es S n _ (led_round es S es s (fun _ he => he) h)

/-- A collection that nothing leads to is a starting point. -/
theorem starts_top {es : List (String × String)} {ts : List String} {t : String} (ht : t ∈ ts)
    (top : ∀ g, (t, g) ∉ es) : t ∈ starts es ts := by
  refine List.mem_filter.mpr ⟨ht, ?_⟩
  have : (Std.HashSet.ofList (es.map Prod.fst)).contains t = false := by
    rw [Std.HashSet.contains_ofList]
    simpa using fun g => top g
  simp [this]

/-- Every collection is a starting point or is led to from one. -/
theorem starts_lead (es : List (String × String)) (ts : List String) : ∀ t ∈ ts, Led es (starts es ts) t := by
  intro t ht
  by_cases h : t ∈ starts es ts
  · exact .start h
  let children := Std.HashSet.ofList (es.map Prod.fst)
  let top := ts.filter fun t => !children.contains t
  have up : ∀ x ∈ top, x ∈ starts es ts := fun x hx =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, by
      rw [Bool.or_eq_true]; exact .inl (List.mem_filter.mp hx).2⟩
  have led : (ledTo es ts.length (Std.HashSet.ofList top)).contains t = true := by
    cases hl : (ledTo es ts.length (Std.HashSet.ofList top)).contains t
    · exact absurd (List.mem_filter.mpr ⟨ht, by rw [Bool.or_eq_true]; exact .inr (congrArg Bool.not hl)⟩) h
    · rfl
  refine ledTo_sound es _ _ _ ?_ t led
  intro x hx
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hx
  exact .start (up x hx)

/-- What each instance's page and an app's first page lead to. -/
structure Browsing : Prop where
  role : ∀ (m : Mapping) (fts : List (String × List Words)) (k : String) (ns : List Words) (p : Sql.Projection)
    (i : Nat), (k, ns) ∈ fts → 2 ≤ ns.length → Sql.projectionIn m.top m.own m.group k ns = some p → i < ns.length →
      (items m.tables).contains (m.player ns i) = true →
        i = m.home k ns ∨
          ∃ c ∈ m.turned fts, c.fact = k ∧ c.player = m.player ns i ∧ c.name = s!"{m.own k}.{i + 1}"
  top : ∀ (es : List (String × String)) (ts : List String) (t : String), t ∈ ts → (∀ g, (t, g) ∉ es) →
    t ∈ starts es ts
  reached : ∀ (es : List (String × String)) (ts : List String), ∀ t ∈ ts, Led es (starts es ts) t

theorem browsing : Browsing where
  role := fun m fts _ _ _ _ h two hp hi paged => every_role m fts h two hp hi paged
  top := fun _ _ _ ht h => starts_top ht h
  reached := starts_lead

/-- The collections an app starts with. -/
def Mapping.first (m : Mapping) (fts : List (String × List Words)) : List String :=
  starts (m.edges fts) (m.tables.map Prod.fst)

end Core.Bootstrap
