import LambdaHost.Core.KernelLoader
import LambdaHost.Core.Rmap
import LambdaHost.Core.Sql
import LambdaHost.Core.Implication
import LambdaHost.Core.Participation
import LambdaHost.VerbalizationIndependence
import Std.Data.HashMap
import Std.Data.HashSet

/- Reconstruction from ordinary AREST relations, including the relations describing
themselves. Row enumeration is irrelevant. A declaration ordinal selects a table key,
a reading position selects a player, and a constraint span refers to a role by identity. -/
namespace Core.Bootstrap
open Verbalization (Words)

def ftOrder := "FactTypeHasDeclarationOrder"
def cOrder := "ConstraintHasDeclarationOrder"
def textOf := "ReadingHasText"
def uses := "ReadingIsUsedByPredicate"
def sub := "ObjectTypeIsSubtypeOfObjectType"
def absorption := "FactTypeHasAssimilationAbsorptionChoice"
def preferred := "SubtypeFactProvidesPreferredIdentifier"
def refMode := "EntityTypeHasReferenceMode"
def independent := "ObjectTypeIsIndependent"
def objectKind := "ObjectTypeIsOfObjectKind"
def instances := "ObjectTypeInstanceIsInstanceOfObjectType"
def impliesMandatory := "ObjectTypeImpliesMandatoryConstraint"

/-- The facts consumed by the structural projection. Other constraints and their
span numbering can share the same tables. -/
def machineRelations := ["StateMachineDefinitionIsForObjectType", "StatusIsInitialInStateMachineDefinition",
  "TransitionIsDefinedInStateMachineDefinition", "TransitionIsFromStatus", "TransitionIsToStatus",
  "TransitionIsTriggeredByEventType", "GuardGuardsTransition", "GuardReferencesFactType"]

def relations := vocabulary ++ [ftOrder, cOrder, textOf, uses, sub, preferred, absorption, refMode, independent,
  objectKind, impliesMandatory] ++
  comparisonRelations ++ machineRelations

def leRow (a b : Fact) : Bool := decide (a.1 :: a.2 ≤ b.1 :: b.2)

private theorem sorted (p : List Fact) : (p.mergeSort leRow).Pairwise (fun a b => leRow a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c h k
    simp only [leRow, decide_eq_true_eq] at *
    exact List.le_trans h k
  · intro a b
    simp only [leRow, Bool.or_eq_true, decide_eq_true_eq]
    exact List.le_total _ _

theorem sorted_perm {p q : List Fact} (h : p.Perm q) :
    p.mergeSort leRow = q.mergeSort leRow := by
  refine List.Perm.eq_of_pairwise ?_ (sorted p) (sorted q)
    ((List.mergeSort_perm p _).trans (h.trans (List.mergeSort_perm q _).symm))
  intro a b _ _ hab hba
  simp only [leRow, decide_eq_true_eq] at hab hba
  exact Prod.ext (List.cons.inj (List.le_antisymm hab hba)).1 (List.cons.inj (List.le_antisymm hab hba)).2

/-- One ordered role sequence. A mandatory binds one role, a uniqueness one or more. -/
def numbering (name : String) (roles : List String) : List Fact :=
  roles.zipIdx.flatMap fun (role, i) =>
    let id := name ++ "." ++ role
    [(sequenceNo, [id, "1"]), (spanPos, [id, toString (i + 1)])]

def subName (a b : String) := String.join (((a ++ " is a subtype of " ++ b).splitOn " ").map capWord)

/-- A recovered model includes the templates used by the verbalization proofs.
Each entry starts with its primary template. -/
structure Model where
  schema : Schema
  mandatoryById : List (String × String × Nat)
  speech : List Verbalization.FactType
  parents : List (Words × Words)
  controls : List Fact
  modes : Modes
  implications : List Implication
deriving Repr, DecidableEq

/-- Grouping consults the roles. Scheduling retains each constraint's identity. -/
def Model.mandatory (m : Model) := m.mandatoryById.map Prod.snd

/-- A subtype link has its own reading and two roles. Its population is the
existing inclusion of the subtype, so it adds no separate application table. -/
def Model.fts (m : Model) : List (String × List Words) :=
  let links := (ofType m.controls sub).filterMap fun
    | [a, b] => some (subName a b)
    | _ => none
  m.speech.filterMap fun f =>
    if links.contains f.name then none else some (f.name, f.players)

def Model.independentTypes (m : Model) : List Words :=
  (ofType m.controls independent).filterMap fun
    | [n] => some (n.splitOn " ")
    | _ => none

/-- Look up each spanned role in the primary argument vector. Its position in the
span can differ from both its primary and its alternate reading positions. -/
def Model.keys (m : Model) := m.schema.ucs.map fun u =>
  let primary := ((m.schema.fts.find? (·.name == u.ft)).map (·.roles.map Prod.fst)).getD []
  (u.ft, u.roles.map primary.idxOf)

def Model.aliases (m : Model) := (Verbalization.entries m.speech).map fun (r, k, _) =>
  (" ".intercalate r.words, k)

/-- Everything the relational map needs, including the name of a separate table
when an objectification would collide with the name of an entity table. -/
def Model.pascal (m : Model) : Std.HashMap String String := Id.run do
  let mut out := {}
  for f in m.speech do
    if let some r := f.readings.head? then
      out := out.insert f.name (String.join ((Verbalization.render f r).words.map capWord))
  return out

abbrev Tables := List (String × List String × List String)

structure Mapping where
  tables : Tables
  ddl : List String
  plans : List Obj
  /-- The grouping and physical names used by the plans also determine
  how a navigated row is read back in primary role order. -/
  group : Grouping
  own : String → String
  top : Words → Words

/-- Step 3 also keeps an identifier in a grouped table while all its
optional columns are empty. The membership relation owns the lifetime
of each reference. Both changes share the writer's SQLite transaction. -/
def referenceDDL (top : Words → Words) (own : String → String) (g : Grouping)
    (fts : List (String × List Words)) (types extra : List Words) : List String :=
  let grouped := Sql.objEnts top g fts
  -- A withdrawn grouped fact clears its cell. Only independent types
  -- have a reference population with a lifetime beyond the last cell.
  -- Do this in the writer's transaction, including on non-UI writes.
  let retained := types.map fun n => String.join (top n)
  let cleanup := (grouped.map Prod.fst).eraseDups.filterMap fun name => do
    guard (!retained.contains name)
    let t := Sql.quote name
    let cols := (grouped.filter (·.1 == name)).map Prod.snd
    let vacant := " AND ".intercalate (cols.map fun c => "NEW." ++ Sql.quote c ++ " IS NULL")
    return "CREATE TRIGGER IF NOT EXISTS " ++ Sql.quote (name ++ ".vacant") ++
      s!" AFTER UPDATE ON {t} WHEN {vacant} BEGIN DELETE FROM {t} WHERE {t} = NEW.{t}; END"
  let tables := extra.map (fun n => Sql.createObj (String.join n) []) ++ cleanup
  let ns := (fts.lookup instances).getD []
  if (g instances ns).isSome || ns.length != 2 then tables else
  let src := Sql.quote (own instances)
  let key := Sql.quote (Sql.ownCol ns 0)
  let ty := Sql.quote (Sql.ownCol ns 1)
  tables ++ types.flatMap fun n =>
    let name := String.join (top n)
    let cols := (grouped.filter (·.1 == name)).map Prod.snd
    if cols.isEmpty && !extra.contains (top n) then [] else
    let t := Sql.quote name
    let lit := "'" ++ (" ".intercalate n).replace "'" "''" ++ "'"
    let empty := String.join (cols.map fun c => " AND " ++ Sql.quote c ++ " IS NULL")
    let trigger := fun action => "CREATE TRIGGER IF NOT EXISTS " ++ Sql.quote (name ++ ".reference." ++ action)
    [trigger "put" ++ s!" AFTER INSERT ON {src} WHEN NEW.{ty} = {lit} BEGIN INSERT OR IGNORE INTO {t} ({t}) VALUES (NEW.{key}); END",
     trigger "drop" ++ s!" AFTER DELETE ON {src} WHEN OLD.{ty} = {lit} BEGIN DELETE FROM {t} WHERE {t} = OLD.{key}{empty}; END"]

def referenceTables (extra : List Words) : Tables :=
  extra.map fun n => let t := String.join n; (t, [t], [t])

/-- The preferred identifier and the complete subtype graph survive separation.
Only the table grouping follows these edges. A choice is attached to one
subtype fact, even when the subject has several supertypes. -/
def storageParents (controls : List Fact) (identifiers : List (Words × Words)) :=
  let choices := ofType controls absorption
  identifiers.filter fun (a, b) =>
    !choices.contains [subName (" ".intercalate a) (" ".intercalate b), "Separate"]

theorem storageParent_iff {p : List Fact} {ids : List (Words × Words)} {a b : Words} :
    (a,b) ∈ storageParents p ids ↔ (a,b) ∈ ids ∧
      [subName (" ".intercalate a) (" ".intercalate b), "Separate"] ∉ ofType p absorption := by
  simp [storageParents]

def Model.storageParents (m : Model) := Bootstrap.storageParents m.controls m.parents

/-- Reconstruct RMAP and the DDL from the same inputs as the census. -/
def Model.mapping (m : Model) : Mapping :=
  let u := m.keys
  let fts := m.fts
  let ps := m.storageParents
  let tops := ps.foldl (fun h p => h.insert p.1 (topIn ps ps.length p.1))
    ({} : Std.HashMap Words Words)
  let top := fun n => tops.getD n n
  let funcs := functionalTopsIn u top fts
  let g := halpinIn u m.mandatory funcs top
  let grouped := (Sql.objEnts top g fts).map Prod.fst
  let names := m.pascal
  let own := fun k => if grouped.contains k then names.getD k k else k
  let extra := independentIn top g fts m.independentTypes
  ⟨Sql.tablesIn top own g u fts ++ referenceTables extra,
   Sql.ddlIn top own g u fts ++ referenceDDL top own g fts m.independentTypes extra,
   Sql.planRowsIn top own g fts, g, own, top⟩

/-- The stored positions specify the order, including when two players are the
same noun. The words delimit the intervening predicate text only. -/
private def speak (ft : FT) (texts : Std.HashMap String String) :
    Except String Verbalization.FactType := do
  let ids := ft.roles.map Prod.fst
  let players := ft.roles.map fun (_, ot) => ot.splitOn " "
  let mut ts := #[]
  for (id, rs) in (ft.primary, ids) :: ft.alts do
    let some text := texts[id]? | throw s!"missing text of {id}"
    let some r := Verbalization.readingOfV players (text.splitOn " ") | throw s!"unreadable text of {id}"
    let t : Verbalization.Template := ⟨rs.map ids.idxOf, r.mids.map Prod.fst, r.tail⟩
    if t.texts.length + 1 != players.length ||
        Verbalization.render ⟨ft.name, players, [t]⟩ t != r then
      throw s!"the text and the positioned players of {id} disagree"
    ts := ts.push t
  return ⟨ft.name, players, ts.toList⟩

private def pairs (p : List Fact) (name : String) : Except String (List (String × String)) :=
  (ofType p name).mapM fun row => match row with
    | [a,b] => pure (a,b)
    | _ => throw s!"invalid arity of {name}"

/-- Ordinals preserve declaration order even after retiring an intervening
declaration. A tie would make a physical choice depend on row enumeration. -/
private def ordered (p : List Fact) (name : String) : Except String (List String) := do
  let rows ← pairs p name
  let mut order : Std.HashMap Nat String := {}
  let mut seen : Std.HashSet String := {}
  for (id, n) in rows do
    let some i := n.toNat? | throw s!"invalid {name} of {id}"
    if seen.contains id || order.contains i then throw s!"ambiguous {name} of {id}"
    seen := seen.insert id
    order := order.insert i id
  return (order.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd

private def hierarchy (p : List Fact) : Except String (List (Words × Words)) := do
  let links ← pairs p sub
  let modes ← pairs p refMode
  let pref := ofType p preferred
  let mut out := #[]
  for a in (links.map Prod.fst).eraseDups do
    let supers := links.filterMap fun (x, y) => if x == a then some y else none
    let chosen := supers.filter fun b => pref.contains [subName a b]
    if (modes.lookup a).isSome then
      if !chosen.isEmpty then throw s!"two identification paths for {a}"
    else
      let [b] := chosen | throw s!"missing or ambiguous identification path for {a}"
      out := out.push (a.splitOn " ", b.splitOn " ")
  let ps := out.toList
  if pref.length != ps.length || (modes.map Prod.fst).eraseDups.length != modes.length then
    throw "unmatched identification path"
  for (a, _) in ps do
    if (ps.lookup (topIn ps ps.length a)).isSome then throw s!"cyclic identification path for {a}"
  return ps

/-- Partition by the declared owners. A role shared by two declarations,
a reading with two owners or a placement across fact types is a refusal. -/
private def declarations (p : List Fact) (order : List String) :
    Except String (List FT × List Verbalization.FactType) := do
  let mut owners : Std.HashMap String String := {}
  let mut readings : Std.HashMap String String := {}
  let mut parts : Std.HashMap String (List Fact) := {}
  for (k, r) in ← pairs p hasRole do
    if owners.contains r then throw s!"duplicate role {r}"
    owners := owners.insert r k
  for (k, r) in ← pairs p hasReading do
    if readings.contains r then throw s!"duplicate reading {r}"
    readings := readings.insert r k
  let mut texts : Std.HashMap String String := {}
  for (id, text) in ← pairs p textOf do
    if texts.contains id then throw s!"conflicting text of {id}"
    texts := texts.insert id text
  let mut preds : Std.HashMap String String := {}
  for (id, pred) in ← pairs p uses do
    if preds.contains id then throw s!"multiple predicates of {id}"
    preds := preds.insert id pred
  for (rel, vs) in p do
    if ![hasRole, playedBy, hasReading, isPrimary, atPos].contains rel then continue
    let owner := if rel == playedBy then vs[1]?.bind (owners[·]?)
      else if rel == atPos then vs[2]?.bind (readings[·]?)
      else if rel == isPrimary then vs[0]?.bind (readings[·]?)
      else vs[0]?
    let some k := owner | throw s!"missing owner in {rel}"
    parts := parts.insert k ((rel, vs) :: parts.getD k [])
  if parts.size != order.length then throw "the declarations and their order disagree"
  let mut fts := #[]
  let mut speech := #[]
  for k in order do
    let rows := parts.getD k []
    let s := reflect rows
    let [ft] := s.fts | throw s!"missing declaration {k}"
    if !completeSeed s || !rows.isPerm (describe s) then throw s!"incomplete roles or readings of {k}"
    let some pred := preds[ft.primary]? | throw s!"missing predicate of {k}"
    if pred.isEmpty || ft.alts.any (fun (r, _) => preds[r]? != some pred) then
      throw s!"readings of {k} disagree on the predicate"
    fts := fts.push ft
    speech := speech.push (← speak ft texts)
  return (fts.toList, speech.toList)

/-- Recover the vocabulary before the rest of the program can be read.
The very same role and reading checks are used in the full reconstruction. -/
def recoverSpeech (rows : List Fact) : Except String (List Verbalization.FactType) := do
  let p := rows.mergeSort leRow
  return (← declarations p (← ordered p ftOrder)).2

private def constraints (p : List Fact) (fts : List FT) :
    Except String (List UC × List (String × String × Nat) × List Implication) := do
  let order ← ordered p cOrder
  let mut owners : Std.HashMap String (FT × Nat) := {}
  for f in fts do
    for ((role, _), j) in f.roles.zipIdx do
      owners := owners.insert role (f, j)
  let classes ← pairs p classified
  let modes ← pairs p modality
  let spansBy ← pairs p spans
  let positionsBy ← pairs p spanPos
  let seqs ← pairs p sequenceNo
  let ix := comparisonIndex p
  let mut implications := #[]
  let mut ucs := #[]
  let mut mcs := #[]
  let implied := (← pairs p impliesMandatory).map Prod.snd
  for (c, k) in classes do
    if k == "MC" && implied.contains c && !order.contains c then continue
    if ["UC", "MC", "SS", "EQ"].contains k && modes.contains (c, "Alethic") && !order.contains c then
      throw s!"missing declaration order of {c}"
  for c in order do
    let [(_, kind)] := classes.filter (·.1 == c) | throw s!"missing or ambiguous type of {c}"
    if (modes.filter (·.1 == c)) != [(c, "Alethic")] then throw s!"missing or ambiguous modality of {c}"
    let rs := (spansBy.filter (·.1 == c)).map Prod.snd
    if kind == "SS" || kind == "EQ" then
      implications := implications.push (← readImplication ix owners c kind rs)
      continue
    let some (ft, j) := rs.head?.bind (owners[·]?) | throw s!"missing role of {c}"
    if !rs.isPerm ((ft.roles.map Prod.fst).filter rs.contains) then throw s!"invalid internal span of {c}"
    let mut byPos : List (String × String) := []
    for role in rs do
      let id := c ++ "." ++ role
      let [(_, i)] := positionsBy.filter (·.1 == id) | throw s!"invalid span numbering of {c}"
      if (seqs.filter (·.1 == id)) != [(id, "1")] then throw s!"invalid span sequence of {c}"
      byPos := (i, role) :: byPos
    let some orderedRoles := (List.range rs.length).mapM (fun i => byPos.lookup (toString (i + 1)))
      | throw s!"invalid span numbering of {c}"
    match kind with
    | "UC" => ucs := ucs.push ⟨c, ft.name, orderedRoles⟩
    | "MC" => if rs.length == 1 then mcs := mcs.push (c, ft.name, j) else throw s!"non-simple mandatory {c}"
    | _ => throw s!"unsupported structural constraint {c}"
  return (ucs.toList, mcs.toList, implications.toList)

/-- Regroup the stored declarations and check the self-description of the eight
relations through ρ. Only the projection is a seed. The remaining declarations
are described by it, and need not themselves define metamodel relations. -/
private def readModel (witness : Schema) (p : List Fact) : Except String Model := do
  let order ← ordered p ftOrder
  let (fts, speech) ← declarations p order
  for (a, b) in ← pairs p sub do
    let k := subName a b
    let some f := fts.find? (·.name == k) | throw s!"missing subtype declaration {k}"
    if f.roles.map Prod.snd != [a, b] then throw s!"wrong subtype players of {k}"
  let (ucs, mandatory, implications) ← constraints p fts
  let modes ← readModes (← pairs p mode) fts
  let core := Schema.mk (fts.filter fun f => vocabulary.contains f.name)
    (ucs.filter fun u => vocabulary.contains u.ft)
  unless (describe core).isPerm (describe witness) do
    throw "the reconstructed model changed the seed"
  let kinds ← pairs p objectKind
  if (kinds.map Prod.fst).eraseDups.length != kinds.length ||
      kinds.any (fun (_, k) => k != "entity" && k != "value") then
    throw "invalid or conflicting object kind"
  let links ← pairs p sub
  let mut marked : Std.HashSet String := {}
  for row in ofType p independent do
    let [n] := row | throw "invalid independence declaration"
    if marked.contains n || !(kinds.map Prod.fst).contains n || (links.lookup n).isSome then
      throw s!"invalid independence declaration for {n}"
    marked := marked.insert n
  let ids ← hierarchy p
  let choices ← pairs p absorption
  if (choices.map Prod.fst).eraseDups.length != choices.length then
    throw "multiple assimilation absorption choices for a fact type"
  for (k, choice) in choices do
    unless links.any (fun (a,b) => subName a b == k) do
      throw s!"no subtype mapping for absorption choice on {k}"
    match choice with
    | "Separate" => pure ()
    | "Absorb" =>
      unless ids.any (fun (a,b) => subName (" ".intercalate a) (" ".intercalate b) == k) do
        throw s!"absorption along a non-identifying path is not implemented for {k}"
    | "Partition" => throw s!"partitioned storage is not implemented for {k}"
    | _ => throw s!"invalid assimilation absorption choice for {k}"
  let controls := p.filter fun f => [sub, independent, refMode, objectKind, absorption].contains f.1 || machineRelations.contains f.1
  return ⟨⟨fts, ucs⟩, mandatory, speech, ids, controls, modes, implications⟩

/-- The raw cells must boot before any of the extended model is read.
The reference schema is used only to check the result. -/
def rebuild (p : List Fact) : Except String Model :=
  match KernelLoader.load givenFuel p with
  | none => .error "invalid self-description or incomplete seed evaluation"
  | some witness =>
    if witness = metaSchema then readModel witness (p.mergeSort leRow)
    else .error "the core readings and the proved seed disagree"

theorem rebuild_seed {p : List Fact} {m : Model} (h : rebuild p = .ok m) :
    KernelCompiler.boot givenFuel (KernelSeed.slice p) = some metaSchema := by
  unfold rebuild at h
  rw [KernelLoader.exact_read] at h
  split at h
  · cases h
  · rename_i s hs
    split at h
    · rename_i eq
      exact hs.trans (congrArg some eq)
    · cases h

/-- Even malformed input has the same verdict under any enumeration. -/
theorem rebuild_perm {p q : List Fact} (h : p.Perm q) : rebuild p = rebuild q := by
  unfold rebuild
  rw [KernelLoader.perm givenFuel h, sorted_perm h]

end Core.Bootstrap
