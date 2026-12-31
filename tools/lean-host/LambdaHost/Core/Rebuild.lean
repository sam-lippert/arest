import LambdaHost.Core.KernelLoader
import LambdaHost.Core.Rmap
import LambdaHost.Core.Sql
import LambdaHost.Core.Implication
import LambdaHost.Core.ValueComparison
import LambdaHost.Core.Participation
import LambdaHost.Core.Membership
import LambdaHost.Core.Unknown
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
def identifiedBy := "EntityTypeIsIdentifiedByValueType"
def independent := "ObjectTypeIsIndependent"
def objectKind := "ObjectTypeIsOfObjectKind"
def instances := "ObjectTypeInstanceIsInstanceOfObjectType"
def descends := "ObjectTypeDescendsFromObjectType"
/-- The memberships the store keeps rows of. The others follow from them (Membership.follow). -/
def kept := Membership.kept instances
def impliesMandatory := "ObjectTypeImpliesMandatoryConstraint"

/-- The facts consumed by the structural projection. Other constraints and their
span numbering can share the same tables. -/
def machineRelations := ["StateMachineDefinitionIsForObjectType", "StatusIsInitialInStateMachineDefinition",
  "TransitionIsDefinedInStateMachineDefinition", "TransitionIsFromStatus", "TransitionIsToStatus",
  "TransitionIsTriggeredByEventType", "StatusIsDefinedInStateMachineDefinition",
  "StatusHasSubMachineStateMachineDefinition", "GuardGuardsTransition", "GuardReferencesFactType"]

def relations := vocabulary ++ [ftOrder, cOrder, textOf, uses, sub, preferred, absorption, refMode, identifiedBy,
  independent, objectKind, impliesMandatory, Unknown.assumption] ++
  comparisonRelations ++ machineRelations

def leRow (a b : Fact) : Bool := decide (a.1 :: a.2 ≤ b.1 :: b.2)

/-- Whether one list of texts stands before another or is it, with no list made to compare them. -/
def leTexts : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then leTexts as bs else decide (a < b)

theorem leTexts_eq : ∀ as bs : List String, leTexts as bs = decide (as ≤ bs)
  | [], bs => by simp [leTexts]
  | a :: as, [] => by simp [leTexts]
  | a :: as, b :: bs => by
    rw [leTexts, leTexts_eq as bs, Bool.eq_iff_iff]
    by_cases h : a = b
    · subst h; simpa [List.cons_le_cons_iff] using fun h => absurd h Std.lt_irrefl
    · simp [h, List.cons_le_cons_iff]

/-- leRow, the facts compared as they are. -/
def leRowFast (a b : Fact) : Bool := if a.1 == b.1 then leTexts a.2 b.2 else decide (a.1 < b.1)
@[csimp] theorem leRow_eq_leRowFast : @leRow = @leRowFast := by
  funext a b
  rw [leRow, ← leTexts_eq, leTexts, leRowFast]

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

deriving instance Repr, DecidableEq for CSchema

/-- The deontic schema of no obligation. -/
def noDuties : CSchema := { ucs := [], mcs := [], rules := [] }

/-- A recovered model includes the templates used by the verbalization proofs.
Each entry starts with its primary template. Its duties are the constraints that warn. -/
structure Model where
  schema : Schema
  mandatoryById : List (String × String × Nat)
  speech : List Verbalization.FactType
  parents : List (Words × Words)
  controls : List Fact
  modes : Modes
  implications : List Implication
  comparisons : List ValueComparison := []
  duties : CSchema := noDuties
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

/-- What a reading of these words is referred to by: the words, a binding hyphen as one of them, and the reading as it is
written, the hyphen at the end of the word it binds to the noun after it. -/
def referredBy (words : List String) : List String :=
  let text := " ".intercalate words
  [text, text.replace " - " "- "].eraseDups

#guard referredBy ["Form", "has", "minimum", "-", "Height"] == ["Form has minimum - Height", "Form has minimum- Height"]
#guard referredBy ["Form", "has", "Height"] == ["Form has Height"]

def Model.aliases (m : Model) := (Verbalization.entries m.speech).flatMap fun (r, k, _) =>
  (referredBy r.words).map (·, k)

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
  /-- The declared subtype pairs. -/
  links : List (Words × Words) := []
  /-- The fact types with a table of their own that a person enters facts of. -/
  takes : List String := []
  /-- The value types whose memberships are not kept. -/
  values : List Words := []

/-- The players of the instance-of fact type, where its facts have a table of their own. -/
def keptPlayers (g : Grouping) (fts : List (String × List Words)) : Option (List Words) := do
  let ns ← fts.lookup instances
  guard ((g instances ns).isNone && ns.length == 2)
  return ns

/-- The fact types the tables are made for: the kept memberships have the table, and the others a view. -/
def storedTypes (g : Grouping) (fts : List (String × List Words)) : List (String × List Words) :=
  if (keptPlayers g fts).isNone then fts else fts.map fun x => if x.1 == instances then (kept, x.2) else x

/-- The fact types with the kept memberships beside the ones that follow from them. -/
def withKept (g : Grouping) (fts : List (String × List Words)) : List (String × List Words) :=
  fts ++ (keptPlayers g fts).toList.map (kept, ·)

/-- Every membership, as a view of the kept rows and the links: a kept row, or one for each type its type descends
from (Membership.follow). It has the name and the columns of the fact type, so it is read as a table is. -/
def membershipView (top : Words → Words) (own : String → String) (g : Grouping)
    (fts : List (String × List Words)) : List String :=
  (keptPlayers g fts).toList.map fun ns =>
    let (x, t, rows) := (Sql.quote (Sql.ownCol ns 0), Sql.quote (Sql.ownCol ns 1), Sql.quote (own kept))
    let above := match (fts.lookup descends).bind (Sql.projectionIn top own g descends) with
      | some { table, columns := [lower, upper], group := none } =>
        s!" UNION SELECT k.{x}, d.{upper} FROM {rows} k JOIN {table} d ON d.{lower} = k.{t}"
      | _ => ""
    s!"CREATE VIEW IF NOT EXISTS {Sql.quote (own instances)} AS SELECT {x}, {t} FROM {rows}" ++ above

/-- Why the memberships cannot be read back from the kept rows, where they cannot. -/
def membershipFault (g : Grouping) (fts : List (String × List Words)) (links : List (Words × Words)) :
    Option String :=
  if (fts.lookup instances).isNone then none
  else if (keptPlayers g fts).isNone then some s!"{instances} has no table of its own"
  else if !links.isEmpty && !((fts.lookup descends).any fun ns => ns.length == 2 && (g descends ns).isNone) then
    some s!"no table of {descends} holds the subtype links"
  else none

/-- The statements of each fact type. A membership is read from the view and put in or dropped from the kept rows. -/
def planRows (top : Words → Words) (own : String → String) (g : Grouping) (fts : List (String × List Words)) :
    List Obj :=
  fts.filterMap fun x => do
    let p ← Sql.planIn top own g x.1 x.2
    let w := if x.1 == instances && (keptPlayers g fts).isSome then (Sql.planIn top own g kept x.2).getD p else p
    return .q [.a x.1, .a p.read, .a w.put, .a w.drop]

/-- Step 3 also keeps an identifier in a grouped table while all its
optional columns are empty. The membership relation owns the lifetime
of each reference: a row for the independent type or for a subtype of it
puts the reference, and the last such row to go takes it. Both changes
share the writer's SQLite transaction. -/
def referenceDDL (top : Words → Words) (own : String → String) (g : Grouping)
    (fts : List (String × List Words)) (types extra : List Words) (links : List (Words × Words)) : List String :=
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
  match keptPlayers g fts with
  | none => tables
  | some ns =>
  let src := Sql.quote (own kept)
  let key := Sql.quote (Sql.ownCol ns 0)
  let ty := Sql.quote (Sql.ownCol ns 1)
  let up := Membership.linksOf links
  tables ++ retained.eraseDups.flatMap fun name =>
    let here := types.filter fun n => String.join (top n) == name
    let cols := (grouped.filter (·.1 == name)).map Prod.snd
    if cols.isEmpty && !here.any (fun n => extra.contains (top n)) then [] else
    let t := Sql.quote name
    let family := (here.flatMap fun n => Membership.below up (" ".intercalate n)).eraseDups
    let lits := family.map fun n => "'" ++ n.replace "'" "''" ++ "'"
    let among := s!" IN ({Sql.commas lits})"
    let empty := String.join (cols.map fun c => " AND " ++ Sql.quote c ++ " IS NULL")
    let trigger := fun action => "CREATE TRIGGER IF NOT EXISTS " ++ Sql.quote (name ++ ".reference." ++ action)
    [trigger "put" ++ s!" AFTER INSERT ON {src} WHEN NEW.{ty}{among} BEGIN INSERT OR IGNORE INTO {t} ({t}) VALUES (NEW.{key}); END",
     trigger "drop" ++ s!" AFTER DELETE ON {src} WHEN OLD.{ty}{among} AND NOT EXISTS (SELECT 1 FROM {src} WHERE {key} = OLD.{key} AND {ty}{among}) BEGIN DELETE FROM {t} WHERE {t} = OLD.{key}{empty}; END"]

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

/-- The subtype pairs the readings say are absorbed. -/
def keptParents (controls : List Fact) (identifiers : List (Words × Words)) :=
  let choices := ofType controls absorption
  identifiers.filter fun (a, b) => choices.contains [subName (" ".intercalate a) (" ".intercalate b), "Absorb"]

/-- The declared subtype pairs, also those stored separately. -/
def Model.links (m : Model) : List (Words × Words) :=
  (ofType m.controls sub).filterMap fun
    | [x, y] => some (x.splitOn " ", y.splitOn " ")
    | _ => none

/-- The map of a grouping: its tables, the statements that make them, and those that read, put and drop a fact. -/
def mapOf (top : Words → Words) (own : String → String) (g : Grouping) (u : List (String × List Nat))
    (fts : List (String × List Words)) (independents extra : List Words) (links : List (Words × Words)) : Mapping where
  tables := Sql.tablesIn top own g u fts ++ referenceTables extra
  ddl := Sql.sinceDDL :: Sql.ddlIn top own g u (storedTypes g fts) ++ membershipView top own g fts ++
    referenceDDL top own g fts independents extra links
  plans := planRows top own g fts
  group := g
  own := own
  top := top
  links := links

/-- The statements of the map with those of the kept memberships, which the program reads by their own name. -/
def Mapping.statements (m : Mapping) (fts : List (String × List Words)) : List Obj :=
  m.plans ++ Sql.planRowsIn m.top m.own m.group ((keptPlayers m.group fts).toList.map (kept, ·))

/-- The map of the fact types a store holds, placed in its tables under the uniqueness constraints u, or the part of it
that some of them have. An own table is named by its fact type, or by its reading where an objectification names its fact type as the
object type's table is named. -/
def mapWith (placed : Placement) (names : Std.HashMap String String) (u : List (String × List Nat))
    (mandatory : List (String × Nat)) (independents : List Words) (links : List (Words × Words))
    (stored : List (String × List Words)) (shown : List (String × List Words) := stored) : Mapping :=
  let top := placed.top
  let found := (placed.group u mandatory).found stored
  let g := (placed.group u mandatory).through found
  let grouped := (Sql.objEnts top g stored).foldl (fun h e => h.insert e.1) ({} : Std.HashSet String)
  let own := fun k => if grouped.contains k then names.getD k k else k
  mapOf top own g u shown independents (independentIn top g stored independents) links

/-- mapWith with the grouping's sets formed once. -/
def mapWithFast (placed : Placement) (names : Std.HashMap String String) (u : List (String × List Nat))
    (mandatory : List (String × Nat)) (independents : List Words) (links : List (Words × Words))
    (stored : List (String × List Words)) (shown : List (String × List Words) := stored) : Mapping :=
  let top := placed.top
  let quick := placed.quick u mandatory
  let found := quick.ask.found stored
  let g := quick.ask.through found
  let grouped := (Sql.objEnts top g stored).foldl (fun h e => h.insert e.1) ({} : Std.HashSet String)
  let own := fun k => if grouped.contains k then names.getD k k else k
  mapOf top own g u shown independents (independentIn top g stored independents) links

@[csimp] theorem mapWith_eq_mapWithFast : @mapWith = @mapWithFast := by
  funext placed names u mandatory independents links stored shown
  simp only [mapWith, mapWithFast, Placement.quick_ask]

/-- Reconstruct RMAP and the DDL from the same inputs as the census. -/
def Model.mapping (m : Model) (stored : List (String × List Words) := m.fts) (u : List (String × List Nat) := m.keys)
    (shown : List (String × List Words) := stored) : Mapping :=
  mapWith (place tableColumns u m.mandatory stored (keptParents m.controls m.parents) m.storageParents) m.pascal u
    m.mandatory m.independentTypes m.links stored shown

/-- A reading of a fact type with these players, from its text and the order in which it visits the roles. -/
def templateOf (name : String) (players : List Words) (id : String) (order : List Nat) (text : String) :
    Except String Verbalization.Template := do
  let some r := Verbalization.readingOfV players (text.splitOn " ") | throw s!"unreadable text of {id}"
  let t : Verbalization.Template := ⟨order, r.mids.map Prod.fst, r.tail⟩
  if t.texts.length + 1 != players.length || Verbalization.render ⟨name, players, [t]⟩ t != r then
    throw s!"the text and the positioned players of {id} disagree"
  return t

/-- The stored positions specify the order, including when two players are the
same noun. The words delimit the intervening predicate text only. -/
private def speak (ft : FT) (texts : Std.HashMap String String) :
    Except String Verbalization.FactType := do
  let ids := ft.roles.map Prod.fst
  let players := ft.roles.map fun (_, ot) => ot.splitOn " "
  let mut ts := #[]
  for (id, rs) in (ft.primary, ids) :: ft.alts do
    let some text := texts[id]? | throw s!"missing text of {id}"
    ts := ts.push (← templateOf ft.name players id (rs.map ids.idxOf) text)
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
  let named := modes.map Prod.fst
  if named.eraseDups.length != named.length then
    let twice := (named.filter fun a => 1 < named.count a).eraseDups
    throw s!"more than one identification for {", ".intercalate twice}"
  if pref.length != ps.length then
    let used := ps.map fun (a, b) => [subName (" ".intercalate a) (" ".intercalate b)]
    let stray := (pref.filter fun r => !used.contains r).map (" ".intercalate ·)
    throw s!"unmatched identification path: {", ".intercalate stray}"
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

/-- What each first member is paired with, in the order of the pairs. -/
private def byFirst (ps : List (String × String)) : Std.HashMap String (List String) :=
  ps.foldr (fun (a, b) h => h.insert a (b :: h.getD a [])) {}

private def constraints (p : List Fact) (fts : List FT) :
    Except String (List UC × List (String × String × Nat) × List Implication × List ValueComparison) := do
  let order ← ordered p cOrder
  let mut owners : Std.HashMap String (FT × Nat) := {}
  for f in fts do
    for ((role, _), j) in f.roles.zipIdx do
      owners := owners.insert role (f, j)
  let classes ← pairs p classified
  let classesOf := byFirst classes
  let modesOf := byFirst (← pairs p modality)
  let spansOf := byFirst (← pairs p spans)
  let positionsOf := byFirst (← pairs p spanPos)
  let seqsOf := byFirst (← pairs p sequenceNo)
  let placed := Std.HashSet.ofList order
  let ix := comparisonIndex p
  let mut implications := #[]
  let mut comparisons := #[]
  let mut ucs := #[]
  let mut mcs := #[]
  let implied := Std.HashSet.ofList ((← pairs p impliesMandatory).map Prod.snd)
  for (c, k) in classes do
    if placed.contains c || k == "MC" && implied.contains c then continue
    if ["UC", "MC", "SS", "EQ", "VC"].contains k && (modesOf.getD c []).contains "Alethic" then
      throw s!"missing declaration order of {c}"
  for c in order do
    let [kind] := classesOf.getD c [] | throw s!"missing or ambiguous type of {c}"
    if modesOf.getD c [] != ["Alethic"] then throw s!"missing or ambiguous modality of {c}"
    let rs := spansOf.getD c []
    if kind == "SS" || kind == "EQ" then
      implications := implications.push (← readImplication ix owners c kind rs)
      continue
    if kind == "VC" then
      comparisons := comparisons.push (← readValueComparison ix c rs)
      continue
    let some (ft, j) := rs.head?.bind (owners[·]?) | throw s!"missing role of {c}"
    if !rs.isPerm ((ft.roles.map Prod.fst).filter rs.contains) then throw s!"invalid internal span of {c}"
    let mut byPos : List (String × String) := []
    for role in rs do
      let id := c ++ "." ++ role
      let [i] := positionsOf.getD id [] | throw s!"invalid span numbering of {c}"
      if seqsOf.getD id [] != ["1"] then throw s!"invalid span sequence of {c}"
      byPos := (i, role) :: byPos
    let some orderedRoles := (List.range rs.length).mapM (fun i => byPos.lookup (toString (i + 1)))
      | throw s!"invalid span numbering of {c}"
    match kind with
    | "UC" => ucs := ucs.push ⟨c, ft.name, orderedRoles⟩
    | "MC" => if rs.length == 1 then mcs := mcs.push (c, ft.name, j) else throw s!"non-simple mandatory {c}"
    | _ => throw s!"unsupported structural constraint {c}"
  return (ucs.toList, mcs.toList, implications.toList, comparisons.toList)

/-- Regroup the stored declarations and check the self-description of the eight
relations through ρ. Only the projection is a seed. The remaining declarations
are described by it, and need not themselves define metamodel relations. -/
def readModel (witness : Schema) (p : List Fact) : Except String Model := do
  let order ← ordered p ftOrder
  let (fts, speech) ← declarations p order
  for (a, b) in ← pairs p sub do
    let k := subName a b
    let some f := fts.find? (·.name == k) | throw s!"missing subtype declaration {k}"
    if f.roles.map Prod.snd != [a, b] then throw s!"wrong subtype players of {k}"
  let (ucs, mandatory, implications, comparisons) ← constraints p fts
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
  return ⟨⟨fts, ucs⟩, mandatory, speech, ids, controls, modes, implications, comparisons, noDuties⟩

/-- The raw cells must boot before any of the extended model is read.
The reference schema is used only to check the result. -/
def rebuild (p : List Fact) : Except String Model :=
  match KernelLoader.load givenFuel p with
  | none => .error "invalid self-description or incomplete seed evaluation"
  | some witness =>
    if witness = metaSchema then readModel witness (p.mergeSort leRow)
    else .error "the core readings and the proved seed disagree"

/-- What rebuild answers, from the seed that the raw cells boot and the rows in their order. -/
def rebuiltFrom (seed : Option Schema) (rows : List Fact) : Except String Model :=
  match seed with
  | none => .error "invalid self-description or incomplete seed evaluation"
  | some witness =>
    if witness = metaSchema then readModel witness rows
    else .error "the core readings and the proved seed disagree"

theorem rebuild_from (p : List Fact) :
    rebuild p = rebuiltFrom (KernelLoader.load givenFuel p) (p.mergeSort leRow) := rfl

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
