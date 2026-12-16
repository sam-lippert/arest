import LambdaHost.Core.Rmap
import LambdaHost.RmapCost
/-
THE APP'S TABLES, AND WHAT A SCHEMA CHANGE ASKS OF THEM. The relational map (Core.Rmap) puts each fact of a declared
fact type in a cell of a table; these are the tables themselves, each with its columns, the storage a schema asks for.
Each declared fact type has an entry (entryOf): grouped on a role, the table of the top of that role's noun and one
column there, the fact type at that role; grouped on none, a table of its own and a column for each role. The map's
tables (tablesOf) are the entries' tables, each once, with the columns of every entry in it, so a fact's cell is in the
table its fact type's entry names, which the map lists with the entry's columns (cellOf_table).

A schema change is installed by what takes storage from the old map's tables to the new's (LambdaHost.RmapCost.ops):
the tables the old map lacks are created and the columns its tables lack are added. Applied to storage holding the old
map's tables, it leaves each table of the new map holding exactly its columns and those it held, and every other table
as it was (tables_apply); so an extension whose map keeps each of the old map's tables with its columns is installed
exactly (tables_exact), and one that regroups a fact type, or absorbs a type into another, leaves the columns it moved
where they were, for a migration to remove.
-/
namespace Core
open Verbalization (Words BReading)

/-- A declared fact type's entry in the map under a grouping, by its name and the nouns of its reading: grouped on a
role, the table of the top of that role's noun and one column there, the fact type at that role; grouped on none, a
table of its own and a column for each role. -/
def entryOf (objs : List Verbalization.Obj) (g : Grouping) (k : String) (ns : List Words) :
    Option (Table × List (String × Nat)) :=
  match g k ns with
  | some j => ns[j]?.map fun n => (.object (topOf objs n), [(k, j)])
  | none => some (.own k, (List.range ns.length).map fun i => (k, i))

/-- The entries of the declared fact types. -/
def entriesOf (objs : List Verbalization.Obj) (g : Grouping) : List (Table × List (String × Nat)) :=
  (declared objs).filterMap fun r => (ftKey objs r).bind fun k => entryOf objs g k (Join.nounsOf r)

/-- The tables of the map under a grouping, each once, with the columns of every entry in it. -/
def tablesOf (objs : List Verbalization.Obj) (g : Grouping) : List (Table × List (String × Nat)) :=
  ((entriesOf objs g).map (·.1)).eraseDups.map fun t =>
    (t, ((entriesOf objs g).filter fun e => e.1 == t).flatMap (·.2))

/-- The map lists each table once. -/
theorem tablesOf_nodup (objs : List Verbalization.Obj) (g : Grouping) : ((tablesOf objs g).map (·.1)).Nodup := by
  simpa [tablesOf, List.map_map, Function.comp_def] using nodup_eraseDups ((entriesOf objs g).map (·.1))

theorem mem_tablesOf_of_entry {objs : List Verbalization.Obj} {g : Grouping} {e : Table × List (String × Nat)}
    (he : e ∈ entriesOf objs g) : ∃ cols, (e.1, cols) ∈ tablesOf objs g ∧ ∀ x ∈ e.2, x ∈ cols := by
  refine ⟨((entriesOf objs g).filter fun e' => e'.1 == e.1).flatMap (·.2), ?_, fun x hx => ?_⟩
  · unfold tablesOf
    exact List.mem_map.mpr ⟨e.1, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩
  · exact List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, hx⟩

/-- A fact's cell is in the table its fact type's entry names, which the map lists with every column of the entry. -/
theorem cellOf_table {objs : List Verbalization.Obj} {g : Grouping} {f : Fact} {c : Table × List String}
    (h : cellOf objs g f = some c) :
    ∃ prim ∈ declared objs, ftKey objs prim = some f.1 ∧ ∃ cs, entryOf objs g f.1 (Join.nounsOf prim) = some (c.1, cs) ∧
      ∃ cols, (c.1, cols) ∈ tablesOf objs g ∧ ∀ x ∈ cs, x ∈ cols := by
  obtain ⟨r, hr, -, hc⟩ := cellOf_spec h
  obtain ⟨hrd, hk⟩ := readingOf_some hr
  have hent : ∀ e, entryOf objs g f.1 (Join.nounsOf r) = some e → e ∈ entriesOf objs g := fun e he =>
    List.mem_filterMap.mpr ⟨r, hrd, by simp [hk, he]⟩
  rcases hc with ⟨j, n, e, hg, hn, -, rfl⟩ | ⟨hg, hown⟩
  · have hE : entryOf objs g f.1 (Join.nounsOf r) = some (.object (topOf objs n), [(f.1, j)]) := by
      simp [entryOf, hg, hn]
    obtain ⟨cols, hcols, hsub⟩ := mem_tablesOf_of_entry (hent _ hE)
    exact ⟨r, hrd, hk, _, hE, cols, hcols, hsub⟩
  · have hc1 : c.1 = .own f.1 := by rcases hown with ⟨ks, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    have hE : entryOf objs g f.1 (Join.nounsOf r) =
        some (.own f.1, (List.range (Join.nounsOf r).length).map fun i => (f.1, i)) := by
      simp [entryOf, hg]
    obtain ⟨cols, hcols, hsub⟩ := mem_tablesOf_of_entry (hent _ hE)
    rw [hc1]
    exact ⟨r, hrd, hk, _, hE, cols, hcols, hsub⟩

/-- What a schema change asks of storage holding the old map's tables: each table of the new map then holds exactly
its columns and those it held, and every other table is as it was. -/
theorem tables_apply (objs objs' : List Verbalization.Obj) (g g' : Grouping) :
    (∀ p ∈ tablesOf objs' g', ∃ cs, RmapCost.lookup ((RmapCost.ops (tablesOf objs g) (tablesOf objs' g')).foldl
        RmapCost.applyOp (tablesOf objs g)) p.1 = some cs ∧
      ∀ c, c ∈ cs ↔ c ∈ p.2 ∨ ∃ oc, RmapCost.lookup (tablesOf objs g) p.1 = some oc ∧ c ∈ oc) ∧
    ∀ t, t ∉ (tablesOf objs' g').map (·.1) → RmapCost.lookup ((RmapCost.ops (tablesOf objs g)
      (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = RmapCost.lookup (tablesOf objs g) t :=
  RmapCost.ops_apply _ _ (tablesOf_nodup objs' g') fun _ _ => rfl

/-- An extension whose map keeps each of the old map's tables with its columns: applied to storage holding the old
map's tables, the change leaves it holding exactly the new map's. -/
theorem tables_exact (objs objs' : List Verbalization.Obj) (g g' : Grouping)
    (hkeep : ∀ p ∈ tablesOf objs g, ∃ cs, (p.1, cs) ∈ tablesOf objs' g' ∧ ∀ c ∈ p.2, c ∈ cs) (t : Table) :
    (RmapCost.lookup (tablesOf objs' g') t = none → RmapCost.lookup ((RmapCost.ops (tablesOf objs g)
      (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = none) ∧
    ∀ cs', RmapCost.lookup (tablesOf objs' g') t = some cs' → ∃ cs, RmapCost.lookup ((RmapCost.ops (tablesOf objs g)
      (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = some cs ∧ ∀ c, c ∈ cs ↔ c ∈ cs' :=
  RmapCost.ops_exact (tablesOf_nodup objs' g') hkeep t

end Core
