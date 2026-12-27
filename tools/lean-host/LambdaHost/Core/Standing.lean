import LambdaHost.Core.PutSteps
import LambdaHost.Core.Served
/-
THE TABLE AN APP IS SERVED FROM GIVES ITS COMMANDS WHAT THEY ASK. The theorems about a command are over any table in
which the reads and the statements it goes through stand for the forms they were built as (Reach.Answered, Sql.Steps).
The definitions a compile publishes are those (stand_answered, stand_steps), and what it prints gives each published
name the meaning it was published with (stand_of). So of the store alone is left to ask that SQLite answers each
statement with the rows it holds (Stored).
-/
namespace Core.Publication
open Mu Algebra Serve Reach

/-- A table gives each definition published the meaning it was published with. -/
def Stand (defs : Defs) (reg : Reg) (ds : Definitions) : Prop := ∀ d ∈ ds, Den defs reg (.s d.1) = Den defs reg (d.2 ())

/-- What a compile prints of the definitions it publishes gives each of them its meaning. -/
theorem stand_of {reg : Reg} {baseText appText : String} {ds : Definitions}
    (h : ServedAs reg baseText appText (ds.map fun d => (d.1, d.2 ()))) :
    ∃ bs ss, Text.file baseText = some bs ∧ Text.file appText = some ss ∧ OnBase (table (table {} bs) ss) ∧
      (∀ k ∈ asksHost, (table (table {} bs) ss)[k]? = none) ∧ Stand (table (table {} bs) ss) reg ds := by
  obtain ⟨bs, ss, h1, h2, h3, h4, h5⟩ := h
  exact ⟨bs, ss, h1, h2, h3, h4, fun d hd => h5 _ (List.mem_map_of_mem hd)⟩

/-- No table that holds the core's definitions gives implode another meaning than the evaluator's. -/
theorem implode_none {defs : Defs} (h : OnBase defs) : defs["implode"]? = none := h.dedupDefs.implode

/-- What SQLite answers for the statements of the app's roles and fact types, over a store that holds what O says. -/
structure Stored (defs : Defs) (reg : Reg) (one many whole : List Obj) (quote : String → String) (db : Obj)
    (w : String → Option Nat) (O : Fact → Prop) (role : String → Nat → List String → List (List String))
    (all : String → List (List String)) : Prop where
  quoted : ∀ x, Den defs reg (.s "quote_str") (.s x) = some (.s (quote x))
  byOne : ∀ k j sql, statement one (.q [.a k, .n (j + 1)]) = some sql → ∀ x,
    Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q [.a x]]) (.q ((role k j [x]).map row))
  bySeveral : ∀ k j sql, statement many (.q [.a k, .n (j + 1)]) = some sql → ∀ xs,
    Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q [.a (listText quote xs)]]) (.q ((role k j xs).map row))
  ofAll : ∀ k sql, statement whole (.a k) = some sql →
    Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q []]) (.q ((all k).map row))
  heldAt : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs
  held : ∀ k vs, vs ∈ all k ↔ O (k, vs)
  fewAt : ∀ k j xs, (role k j xs).length < 2 ^ 62
  wide : ∀ k vs, O (k, vs) → w k = some vs.length

/-- A role's statement, found by the role, is the one its definition gives. -/
private theorem said_of {p : String} {rows : List Obj}
    (shape : ∀ r ∈ rows, ∃ k n sql, r = .q [.q [.a k, .n n], .a sql]) {k : String} {n : Nat} {sql : String}
    (h : statement rows (.q [.a k, .n n]) = some sql) :
    (Sql.roleName p k n, Form.const (.a sql)) ∈ Sql.roleDefs p rows := by
  simp only [statement, Option.bind_eq_some_iff] at h
  obtain ⟨r, found, h⟩ := h
  have hr := List.mem_of_find?_eq_some found
  have hk := List.find?_some found
  obtain ⟨k', n', sql', rfl⟩ := shape r hr
  obtain rfl : sql' = sql := by simpa using h
  have hk : Obj.q [.a k', .n n'] = .q [.a k, .n n] := (DS.beq_iff _ _).mp hk
  simp only [Obj.q.injEq, List.cons.injEq, Obj.a.injEq, Obj.n.injEq, and_true] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact List.mem_filterMap.mpr ⟨_, hr, rfl⟩

section
variable {defs : Defs} {reg : Reg} {mapping : Bootstrap.Mapping} {fts : NavPolicy.Types} {A : App} {ix : Obj}
  {served : List (String × Form)} (h : Stand defs reg (operations mapping fts A ix served))
include h

private theorem first {d : String × (Unit → V)} (hd : d ∈ (operations mapping fts A ix served).take 12) :
    Den defs reg (.s d.1) = Den defs reg (d.2 ()) := h d (List.mem_of_mem_take hd)

private theorem statement_stands {d : String × Form}
    (hd : d ∈ Sql.roleDefs Sql.oneAt (Sql.roleRows mapping.top mapping.own mapping.group
        (Bootstrap.withKept mapping.group fts)) ++
      Sql.roleDefs Sql.manyAt (roleSetRows mapping (Bootstrap.withKept mapping.group fts)) ++
      Sql.planDefs (mapping.statements fts ++ [Sql.sinceRow])) : Reach.Stands defs reg d.1 d.2 :=
  h (d.1, fun _ => d.2.toV) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun x : String × Form => (x.1, fun (_ : Unit) => x.2.toV)) hd))))

/-- **The reads an app is served by are those its commands are proved over**, so that of the store is asked only what
SQLite answers. -/
theorem stand_answered (hB : OnBase defs) (hix : ix = Sql.keyed (mapping.statements fts)) {quote : String → String}
    {db : Obj} {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
    {all : String → List (List String)}
    (store : Stored defs reg (Sql.roleRows mapping.top mapping.own mapping.group (Bootstrap.withKept mapping.group fts))
      (roleSetRows mapping (Bootstrap.withKept mapping.group fts)) (mapping.statements fts) quote db w O role all) :
    Answered defs reg (Sql.roleRows mapping.top mapping.own mapping.group (Bootstrap.withKept mapping.group fts))
      (roleSetRows mapping (Bootstrap.withKept mapping.group fts)) (mapping.statements fts) quote db w O role all where
  roles := first h (.tail _ (.tail _ (.head _)))
  rows := first h (.tail _ (.tail _ (.tail _ (.head _))))
  roleSets := first h (.tail _ (.head _))
  oneSaid k n sql hs := statement_stands h (d := (_, _)) (List.mem_append_left _ (List.mem_append_left _ (said_of (by
    intro r hr
    obtain ⟨⟨k, ns⟩, _, hr⟩ := List.mem_flatMap.mp hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hr
      exact ⟨_, _, _, rfl⟩) hs)))
  manySaid k n sql hs := statement_stands h (d := (_, _)) (List.mem_append_left _ (List.mem_append_right _ (said_of (by
    intro r hr
    obtain ⟨⟨k, ns⟩, _, hr⟩ := List.mem_flatMap.mp hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hr
      exact ⟨_, _, _, rfl⟩) hs)))
  load := hix ▸ first h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  implode := implode_none hB
  quoted := store.quoted
  byOne := store.byOne
  bySeveral := store.bySeveral
  ofAll := store.ofAll
  heldAt := store.heldAt
  held := store.held
  fewAt := store.fewAt
  wide := store.wide

/-- **The statements a write sends are the mapping's**, found by the names of its facts' types, and those that keep
what was entered since the store was built. -/
theorem stand_steps {T : List (String × Sql.Plan)} (plans : mapping.statements fts = T.map Sql.planO) :
    Sql.Steps defs reg (T ++ [(Sql.since, Sql.sincePlan)]) := by
  have row_ : ∀ k p, (T ++ [(Sql.since, Sql.sincePlan)]).lookup k = some p →
      Sql.planO (k, p) ∈ mapping.statements fts ++ [Sql.sinceRow] := by
    intro k p hp
    rw [plans, show [Sql.sinceRow] = [(Sql.since, Sql.sincePlan)].map Sql.planO from rfl, ← List.map_append]
    refine List.mem_map_of_mem ?_
    have := (Sql.filter_lookup k (T ++ [(Sql.since, Sql.sincePlan)])).1
    rw [hp] at this
    exact (List.mem_filter.mp (List.mem_of_mem_head? this)).1
  exact ⟨fun k p hp => statement_stands h (d := (_, _)) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, row_ k p hp, .tail _ (.head _)⟩)),
    fun k p hp => statement_stands h (d := (_, _)) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, row_ k p hp, .tail _ (.tail _ (.head _))⟩))⟩

/-- The other reads stand for theirs. -/
theorem stand_operations :
    Reach.Stands defs reg "app:put_steps" Sql.putStepsF ∧ Reach.Stands defs reg "app:drop_steps" Sql.dropStepsF ∧
      Reach.Stands defs reg "app:query" (Ask.queryF ix) ∧ Reach.Stands defs reg "app:read_sql" (Sql.readSqlF ix) ∧
      Reach.Stands defs reg "app:read" (Sql.readF ix) ∧ Reach.Stands defs reg "app:tools" (toolsF (served.map (·.1))) ∧
      Reach.Stands defs reg "app:checked" (toolsF ((served.map (·.1)).filter checkedVerbs.contains)) ∧
      Den defs reg (.s "app:model") = Den defs reg (closeStrataAV (strataA A.whole)) := by
  have at_ : ∀ (i : Nat) (d : String × (Unit → V)), ((operations mapping fts A ix served).take 12)[i]? = some d →
      Den defs reg (.s d.1) = Den defs reg (d.2 ()) := fun i d hd => first h (List.mem_of_getElem? hd)
  exact ⟨at_ 5 (_, _) rfl, at_ 6 (_, _) rfl, at_ 9 (_, _) rfl, at_ 4 (_, _) rfl, at_ 7 (_, _) rfl, at_ 10 (_, _) rfl,
    at_ 11 (_, _) rfl, at_ 0 (_, _) rfl⟩

end

/-- What is proved of the table a compile prints. -/
structure Standing (reg : Reg) : Prop where
  /-- each published name has the meaning it was published with -/
  means : type_of% (@stand_of reg)
  /-- the reads are those the commands are proved over -/
  reads : ∀ defs, type_of% (@stand_answered defs reg)
  /-- the statements are the mapping's -/
  writes : ∀ defs, type_of% (@stand_steps defs reg)
  others : ∀ defs, type_of% (@stand_operations defs reg)

theorem standing (reg : Reg) : Standing reg :=
  ⟨@stand_of reg, fun defs => @stand_answered defs reg, fun defs => @stand_steps defs reg,
    fun defs => @stand_operations defs reg⟩

end Core.Publication
