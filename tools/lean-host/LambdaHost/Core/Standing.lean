import LambdaHost.Core.PutSteps
import LambdaHost.Core.Served
import LambdaHost.Core.SqliteDriver
import LambdaHost.Core.TextTable
/-
THE TABLE AN APP IS SERVED FROM GIVES ITS COMMANDS WHAT THEY ASK. The theorems about a command are over any table in
which the reads it goes through stand for the forms they were built as, and of a store that answers what it is asked
(Reach.Answered) and says the steps of a write (Sql.Steps). The definitions a compile publishes are those, over the
places of the app's mapping and the driver of SQLite (stand_answered, stand_steps), and what it prints gives each
published name the meaning it was published with (stand_of). So of the store alone is left to ask that SQLite answers each
statement with the rows it holds (Stored).
-/
namespace Core.Publication
open Mu Algebra Serve Reach

/-- A table gives each definition published the meaning it was published with. -/
def Stand (defs : Defs) (reg : Reg) (ds : Definitions) : Prop := ∀ d ∈ ds, Den defs reg (.s d.1) = Den defs reg (d.2 ())

/-- What a compile prints of the definitions it publishes gives each of them its meaning. -/
theorem stand_of {reg : Reg} {baseText appText : String} {ds : Definitions}
    (h : ServedAs Sql.driver reg baseText appText (ds.map fun d => (d.1, d.2 ()))) :
    ∃ bs ss, Text.file baseText = some bs ∧ Text.file appText = some ss ∧ OnBase (table (table {} bs) ss) ∧
      (∀ k ∈ asksHost, (table (table {} bs) ss)[k]? = none) ∧ Sql.Driven (table (table {} bs) ss) reg ∧
        Stand (table (table {} bs) ss) reg ds := by
  obtain ⟨bs, ss, h1, h2, h3, h4, hv, h5⟩ := h
  exact ⟨bs, ss, h1, h2, h3, h4, fun p hp => Den_def _ _ (hv p hp), fun d hd => h5 _ (List.mem_map_of_mem hd)⟩

/-- What SQLite answers for the statements of the places, over a store that holds what O says. -/
structure Stored (defs : Defs) (reg : Reg) (ps : List Sql.Place) (db : Obj)
    (w : String → Option Nat) (O : Fact → Prop) (role : String → Nat → List String → List (List String))
    (all : String → List (List String)) : Prop where
  byOne : ∀ x ∈ ps, ∀ (j : Nat) (c : String), x.reads.columns[j]? = some c → ∀ v, Ans defs reg (.prim "sqlite:query")
    (.q [db, .a (x.reads.selectCols x.reads.columns (some c)), .q [.a v]]) (.q ((role x.ft j [v]).map row))
  bySeveral : ∀ x ∈ ps, ∀ (j : Nat) (c : String), x.reads.columns[j]? = some c → ∀ vs, Ans defs reg (.prim "sqlite:query")
    (.q [db, .a (x.reads.among c), .q [.a (Sql.listText vs)]]) (.q ((role x.ft j vs).map row))
  ofAll : ∀ x ∈ ps, Ans defs reg (.prim "sqlite:query") (.q [db, .a (x.reads.selectCols x.reads.columns), .q []])
    (.q ((all x.ft).map row))
  heldAt : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs
  held : ∀ k vs, vs ∈ all k ↔ O (k, vs)
  fewAt : ∀ k j xs, (role k j xs).length < 2 ^ 62
  wide : ∀ k vs, O (k, vs) → w k = some vs.length

/-- A fact type that a store can be asked of has its place among them. -/
theorem placed_mem {ps : List Sql.Place} {k : String} (h : Sql.placedIn (Sql.placesOf ps) k = true) : ∃ x ∈ ps, x.ft = k := by
  obtain ⟨_, hp, e⟩ := List.any_eq_true.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact ⟨x, hx, eq_of_beq e⟩

/-- And a role that it can be asked by, its column. -/
theorem role_mem {ps : List Sql.Place} {k : String} {j : Nat} (h : Sql.atRole (Sql.placesOf ps) (k, j + 1) = true) :
    ∃ x ∈ ps, x.ft = k ∧ ∃ c, x.reads.columns[j]? = some c := by
  obtain ⟨_, hp, e⟩ := List.any_eq_true.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  exact ⟨x, hx, e.1, _, List.getElem?_eq_getElem e.2.2⟩

/-- The statements of a fact: those of its fact type's place, and of what was entered since the store was built. -/
def planAt (ps : List Sql.Place) (k : String) : Sql.Plan := match ps.find? (·.ft == k) with
  | some x => x.plan
  | none => Sql.sincePlan

section
variable {defs : Defs} {reg : Reg} {mapping : Bootstrap.Mapping} {fts : NavPolicy.Types} {A : App} {ix : Obj}
  {served : List String} (h : Stand defs reg (operations mapping fts A ix served))
include h

private theorem first {d : String × (Unit → V)} (hd : d ∈ (operations mapping fts A ix served).take 10) :
    Den defs reg (.s d.1) = Den defs reg (d.2 ()) := h d (List.mem_of_mem_take hd)

private theorem placed_stands {x : Sql.Place} (hx : x ∈ mapping.placed fts) :
    Den defs reg (.s (Files.named x.ft)) = Den defs reg (Made.madeV "kind:table" x.obj) :=
  h (Files.named x.ft, fun _ => Made.madeV "kind:table" x.obj)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun d : String × V => (d.1, fun (_ : Unit) => d.2))
        (List.mem_map_of_mem (f := fun x : Sql.Place => (Files.named x.ft, Made.madeV "kind:table" x.obj)) hx))))))

variable (hB : OnBase defs) (driven : Sql.Driven defs reg) (fits : ∀ x ∈ mapping.placed fts, x.fits = true)
include hB driven fits

/-- **The reads an app is served by are those its commands are proved over**, so that of the store is asked only what
SQLite answers. -/
theorem stand_answered (hix : ix = Sql.namesIx (Sql.placesOf (mapping.placed fts))) {db : Obj} {w : String → Option Nat}
    {O : Fact → Prop} {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
    (store : Stored defs reg (mapping.placed fts) db w O role all) :
    Answered defs reg (Sql.placesOf (mapping.placed fts)) db w O role all where
  roles := first h (.tail _ (.tail _ (.head _)))
  rows := first h (.tail _ (.tail _ (.tail _ (.head _))))
  roleSets := first h (.tail _ (.head _))
  load := hix ▸ first h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  asked := (Files.stand hB).2.2.1
  ofSome := ⟨Sql.boundO, fun xs => .named rfl ((driven _ (.tail _ (.head _))).trans (Made.Den_lam hB.baseDefs _))
      (Sql.values_run hB.coreDefs hB.dedupDefs.implode (Quoted.Den_quote hB.quoteDefs) xs), fun k j hk xs => by
    obtain ⟨x, hx, rfl, c, hc⟩ := role_mem hk
    exact Files.among_run hB.coreDefs (Files.stand hB).2.1 (Sql.place_stands hB driven (fits x hx) (placed_stands h hx))
      (Sql.at_served hB.coreDefs x.reads hc (rows := fun xs => .q ((role x.ft j xs).map row))
        (by
          have none_ : role x.ft j [] = [] := List.eq_nil_iff_forall_not_mem.mpr fun vs hv => by cases ((store.heldAt _ _ _ _).mp hv).2
          show Obj.q ((role x.ft j []).map row) = _
          rw [none_]; rfl)
        (store.byOne x hx j c hc) (store.bySeveral x hx j c hc) xs)⟩
  ofAll k hk := by
    obtain ⟨x, hx, rfl⟩ := placed_mem hk
    exact Files.read_run hB.coreDefs (Files.stand hB).1 (Sql.place_stands hB driven (fits x hx) (placed_stands h hx))
      (Sql.read_served hB.coreDefs x.reads (store.ofAll x hx))
  heldAt := store.heldAt
  held := store.held
  fewAt := store.fewAt
  wide := store.wide

/-- **The steps a write sends are the statements of the mapping** at each fact's values, and those that keep what was
entered since the store was built. -/
theorem stand_steps : Sql.Steps defs reg
    (fun f => Sql.placedIn (Sql.placesOf (mapping.placed fts)) f.1 = true ∨ f.1 = Sql.since)
    (fun f => Sql.stepO (planAt (mapping.placed fts) f.1).put f) (fun f => Sql.stepO (planAt (mapping.placed fts) f.1).drop f) := by
  obtain ⟨_, _, _, put, drop⟩ := Files.stand (reg := reg) hB
  have since : Reach.Stands defs reg (Files.named Sql.since) Sql.sinceServedF :=
    (driven _ (.tail _ (.tail _ (.head _)))).trans (Made.Den_lam hB.baseDefs _)
  have steps : ∀ f : Fact, (Sql.placedIn (Sql.placesOf (mapping.placed fts)) f.1 = true ∨ f.1 = Sql.since) →
      Ans defs reg (.prim "file:put") f.obj (Sql.stepO (planAt (mapping.placed fts) f.1).put f) ∧
        Ans defs reg (.prim "file:drop") f.obj (Sql.stepO (planAt (mapping.placed fts) f.1).drop f) := by
    rintro ⟨k, vs⟩ hf
    unfold planAt
    cases found : (mapping.placed fts).find? (·.ft == k) with
    | some x =>
      obtain rfl : x.ft = k := by simpa using List.find?_some found
      have hx := List.mem_of_find?_eq_some found
      have stands := Sql.place_stands hB driven (fits x hx) (placed_stands h hx)
      have served := Sql.steps_served (reg := reg) hB.coreDefs x (vs.map .a)
      exact ⟨Files.step_run hB.coreDefs (x := (x.ft, vs)) rfl put stands served.1,
        Files.step_run hB.coreDefs (x := (x.ft, vs)) rfl drop stands served.2⟩
    | none =>
      obtain rfl : k = Sql.since := hf.resolve_left fun hk => by
        obtain ⟨x, hx, e⟩ := placed_mem hk
        exact List.find?_eq_none.mp found x hx (by simpa using e)
      have served := Sql.steps_since (reg := reg) hB.coreDefs (vs.map .a)
      exact ⟨Files.step_run hB.coreDefs (x := (Sql.since, vs)) rfl put since served.1,
        Files.step_run hB.coreDefs (x := (Sql.since, vs)) rfl drop since served.2⟩
  exact ⟨fun f hf => (steps f hf).1, fun f hf => (steps f hf).2⟩

omit driven fits in
/-- The other reads stand for theirs. -/
theorem stand_operations :
    Reach.Stands defs reg "app:put_steps" Sql.putStepsF ∧ Reach.Stands defs reg "app:drop_steps" Sql.dropStepsF ∧
      Reach.Stands defs reg "app:query" (Ask.queryF ix) ∧ Reach.Stands defs reg "app:tools" (toolsF served) ∧
      Reach.Stands defs reg "app:checked" (toolsF (served.filter checkedVerbs.contains)) ∧
      Den defs reg (.s "app:model") = Den defs reg (closeStrataAV (strataA A.whole)) := by
  have at_ : ∀ (i : Nat) (d : String × (Unit → V)), ((operations mapping fts A ix served).take 10)[i]? = some d →
      Den defs reg (.s d.1) = Den defs reg (d.2 ()) := fun i d hd => first h (List.mem_of_getElem? hd)
  refine ⟨at_ 4 (_, _) rfl, at_ 5 (_, _) rfl, at_ 7 (_, _) rfl, at_ 8 (_, _) rfl, at_ 9 (_, _) rfl, (at_ 0 (_, _) rfl).trans (Parts.model_called hB.coreDefs.base hB.coreDefs.while_ ?_)⟩
  exact fun p hp d hd => h d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hd⟩))

end

/-- **What a check of a store calls is the check of each constraint** (judgedF): of those that refuse a write, and of
those that warn. -/
theorem stand_judges {defs : Defs} {reg : Reg} (hB : OnBase defs) {A : App} (h : Stand defs reg (judges A))
    (parts : Parts.Held defs reg (judgeParts A)) :
    Reach.Stands defs reg "app:judged" (judgedF A.S A.ik A.ns) ∧
      Reach.Stands defs reg "app:owing" (judgedF A.says.D A.ik A.says.dns) := by
  have same : ∀ (S : CSchema) (ns : List String), Parts.Held defs reg (Parts.ofChecks S A.ik) →
      Parts.Same defs reg (judgedBy (Parts.checksCalled S A.ik) S A.ik ns) (judgedF S A.ik ns) := fun S ns hp =>
    Parts.same_comp hB.coreDefs.base rfl (Parts.same_comp hB.coreDefs.base rfl (Parts.same_comp hB.coreDefs.base (Parts.checks_called hB.coreDefs.base hp) rfl))
  exact ⟨(h _ (.head _)).trans (same _ _ fun p hp => parts p (List.mem_append_left _ hp)),
    (h _ (.tail _ (.head _))).trans (same _ _ fun p hp => parts p (List.mem_append_right _ hp))⟩

/-- What is proved of the table a compile prints. -/
structure Standing (reg : Reg) : Prop where
  /-- each published name has the meaning it was published with -/
  means : type_of% (@stand_of reg)
  /-- the reads are those the commands are proved over -/
  reads : ∀ defs, type_of% (@stand_answered defs reg)
  /-- the statements are the mapping's -/
  writes : ∀ defs, type_of% (@stand_steps defs reg)
  others : ∀ defs, type_of% (@stand_operations defs reg)
  /-- what judges a store calls each constraint's check -/
  judges : ∀ defs, type_of% (@stand_judges defs reg)

theorem standing (reg : Reg) : Standing reg :=
  ⟨@stand_of reg, fun defs => @stand_answered defs reg, fun defs => @stand_steps defs reg,
    fun defs => @stand_operations defs reg, fun defs => @stand_judges defs reg⟩

end Core.Publication
