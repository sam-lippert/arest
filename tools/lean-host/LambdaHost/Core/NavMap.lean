import LambdaHost.Core.Resource
import LambdaHost.Core.Keyed
import LambdaHost.Core.RoleReads
import LambdaHost.Core.DedupRuns

/- The patterns listed by nav and the plans used by read come from the same
ordered routes. This covers selection of a plan for a nonempty path. The
later query for witnesses, links and controls depends on the population. -/
namespace Core.Serve.Resource
open Verbalization (Words)
open Keyed (headO keyed_find)

def Route.advertised (r : Route) : List String :=
  ["/" ++ r.table ++ String.join (r.fixed.map fun c => s!"/\{{c}}"), r.table, r.kind]

theorem routes_advertised (tabs : Bootstrap.Tables) :
    (routes tabs).map Route.advertised = navRows tabs := by
  simp only [routes, List.map_flatMap, List.map_map, Function.comp_def, Route.advertised, navRows]

variable (m : Bootstrap.Mapping) (fts : List (String × List Words))

/-- The keys in the compiled rows are independent even of the SQL derived from the readings. -/
theorem plan_keys :
    ((routes (m.pages fts)).map (rowFor m fts (shared m fts))).map headO =
      (routes (m.pages fts)).map (fun r => routeKey r.table r.fixed.length) := by
  rw [List.map_map]
  rfl

/-- The form used by read projects the table and arity from its first argument.
All other inputs, including the database and caller, disappear before lookup. -/
theorem match_key (db caller : Obj) (name : String) (xs extra : List Obj) :
    evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
      atKeyP (.q [routeKey name xs.length, plans m fts]) := by
  rfl

theorem match_independent (db db' caller caller' : Obj) (name : String) (xs ys extra extra' : List Obj)
    (h : xs.length = ys.length) :
    evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
      evF (matchF m fts) (.q [db', caller', .q (.q (.a name :: ys) :: extra')]) := by
  rw [match_key, match_key, h]

private theorem key_test (r : Route) (name : String) (arity : Nat) :
    Obj.beq (headO (rowFor m fts (shared m fts) r)) (routeKey name arity) =
      (r.table == name && r.fixed.length == arity) := by
  change (r.table == name && (r.fixed.length == arity && true)) = _
  rw [Bool.and_true]

/-- Below the keyed index size limit, selection returns every matching plan
in map order, including an empty list for an unadvertised table and arity. -/
theorem match_exact (hn : (navRows (m.pages fts)).length < 2 ^ 62)
    (db caller : Obj) (name : String) (xs extra : List Obj) :
    evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
      some (.q (((routes (m.pages fts)).filter fun r => r.table == name && r.fixed.length == xs.length).map
        (rowFor m fts (shared m fts)))) := by
  rw [← routes_advertised, List.length_map] at hn
  obtain ⟨ix, hi, look⟩ := keyed_find ((routes (m.pages fts)).map (rowFor m fts (shared m fts))) (by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, rfl⟩) (by simpa using hn)
  rw [match_key, plans, hi]
  change atKeyP (.q [routeKey name xs.length, ix]) = _
  rw [(look _).1, List.filter_map]
  simp only [Function.comp_def, key_test]

/-! ## Requests for the actions of one subject -/

namespace Subject

def probe (id k : String) : Obj := .q [RoleRead.roleObj (k, 1), .a id]

/-- Cut the emitted form at the registered app:roles call. No population enters
the choice or number of probes. Repeated names issue repeated requests. -/
theorem requests (ks : List String) (db : Obj) (id : String) :
    subjectRowsF ks = .comp (.prim "app:roles") (.pair (.sel 1) (subjectProbesF ks)) ∧
    evF (.pair (.sel 1) (subjectProbesF ks)) (.q [db, .a id]) =
      some (.q [db, .q (ks.map (probe id))]) ∧
    (ks.map (probe id)).length = ks.length := by
  refine ⟨rfl, ?_, List.length_map _⟩
  have h : evF (subjectProbesF ks) (.q [db, .a id]) = some (.q (ks.map (probe id))) := by
    rw [subjectProbesF, evF_listF, List.mapM_map, mapM_some _ (probe id)]
    · rfl
    · intro _ _; rfl
  rw [evF_pair, h]
  rfl

def sqlArgsF (ix : Obj) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let sql := Form.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair role (.const ix))))
  listF [.sel 1, sql, listF [.comp (.sel 2) (.sel 2)]]

def tagF : Form := .comp (.alpha (.prim "apndl")) (.prim "distl")

def roleQueryF (ix : Obj) : Form :=
  let tag := Form.comp (.sel 1) (.comp (.sel 1) (.sel 2))
  let rows := Form.comp (.prim "sqlite:query") (sqlArgsF ix)
  .comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair tag rows))

/-- The registered reader distributes the requests, queries once per probe,
tags the returned rows and collects the batches. -/
theorem reader (ix : Obj) :
    readRolesF ix = .comp (.prim "dedup") (.comp (.prim "concat")
      (.comp (.alpha (roleQueryF ix)) (.prim "distl"))) := by
  rw [RoleRead.readRoles_emitted]
  rfl

/-- With a statement at the first-role key, its only bound parameter is the subject. -/
theorem sql_argument (ix db : Obj) (id k sql : String) (rest : List Obj)
    (h : atKeyP (.q [RoleRead.roleObj (k, 1), ix]) =
      some (.q (.q [RoleRead.roleObj (k, 1), .a sql] :: rest))) :
    evF (sqlArgsF ix) (.q [db, probe id k]) = some (.q [db, .a sql, .q [.a id]]) := by
  let lookup := Form.comp (.prim "theta:at_key")
    (.pair (.comp (.sel 1) (.sel 2)) (.const ix))
  have e : evF lookup (.q [db, probe id k]) = some (.q (.q [RoleRead.roleObj (k, 1), .a sql] :: rest)) := h
  change evF (listF [.sel 1, .comp (.sel 2) (.comp (.sel 1) lookup), listF [.comp (.sel 2) (.sel 2)]]) _ = _
  simp only [evF_listF, List.mapM_cons, List.mapM_nil, evF_comp, e, Option.bind_some]
  rfl

/-- Cut each roleQueryF just before sqlite:query. When each requested key
has a plan, the distributed argument list contains one statement per name. -/
def Arguments (ix db : Obj) (id : String) (ks : List String) (sql : String → String) : Prop :=
  let args := ks.map fun k => Obj.q [db, .a (sql k), .q [.a id]]
  evF (.comp (.alpha (sqlArgsF ix)) (.prim "distl")) (.q [db, .q (ks.map (probe id))]) =
    some (.q args) ∧ args.length = ks.length

theorem arguments (ix db : Obj) (id : String) (ks : List String) (sql : String → String)
    (plans : ∀ k ∈ ks, ∃ rest, atKeyP (.q [RoleRead.roleObj (k, 1), ix]) =
      some (.q (.q [RoleRead.roleObj (k, 1), .a (sql k)] :: rest))) :
    Arguments ix db id ks sql := by
  refine ⟨?_, List.length_map _⟩
  rw [evF_comp, evF_prim, prim_distl, Option.bind_some, evF_alpha, List.map_map, List.mapM_map,
    mapM_some _ (fun k => Obj.q [db, .a (sql k), .q [.a id]])]
  · rfl
  intro k hk
  obtain ⟨rest, h⟩ := plans k hk
  exact sql_argument ix db id k (sql k) rest h

/- SQL execution is external. These are the replies of a correct first-role
query, in population order, before tagging and duplicate elimination. -/
def batch (P : List Fact) (id k : String) : List Fact :=
  (sliceOf P k).filter fun f => f.2.head? == some id

def replies (P : List Fact) (id : String) (ks : List String) : List Obj :=
  dedupL ((ks.flatMap (batch P id)).map Fact.obj)

theorem tag_batch (P : List Fact) (id k : String) :
    evF tagF (.q [.a k, .q ((batch P id k).map fun f => row f.2)]) = some (popObj (batch P id k)) := by
  rw [tagF, evF_comp, evF_prim, prim_distl, Option.bind_some, evF_alpha, List.map_map,
    List.mapM_map, mapM_some _ Fact.obj]
  · rfl
  intro f hf
  have hk : f.1 = k := eq_of_beq (List.mem_filter.mp (List.mem_filter.mp hf).1).2
  subst k
  rfl

theorem collect (P : List Fact) (id : String) (ks : List String) :
    evF RoleRead.collectF (.q (ks.map fun k => popObj (batch P id k))) = some (.q (replies P id ks)) := by
  let bs := ks.map fun k => (batch P id k).map Fact.obj
  have e : (ks.map fun k => popObj (batch P id k)) = bs.map Obj.q := by rw [List.map_map]; rfl
  rw [e, RoleRead.collectF, evF_comp, evF_prim, prim_concat, Option.bind_some, evF_prim, prim_dedup]
  simp only [replies, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def, bs]

theorem reply_iff (P : List Fact) (id : String) (ks : List String) (o : Obj) :
    o ∈ replies P id ks ↔ ∃ f ∈ P, f.1 ∈ ks ∧ f.2.head? = some id ∧ f.obj = o := by
  simp only [replies, mem_dedupL, List.mem_map, List.mem_flatMap, batch, sliceOf, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨k, hk, ⟨hf, rfl⟩, hi⟩, rfl⟩
    exact ⟨f, hf, hk, hi, rfl⟩
  · rintro ⟨f, hf, hk, hi, rfl⟩
    exact ⟨f, ⟨f.1, hk, ⟨hf, rfl⟩, hi⟩, rfl⟩

/-- Arbitrary changes outside the selected relations and first-role player
preserve reply membership, even when the two populations differ in order. -/
theorem local_replies (P Q : List Fact) (id : String) (ks : List String)
    (same : ∀ f : Fact, f.1 ∈ ks → f.2.head? = some id → (f ∈ P ↔ f ∈ Q)) (o : Obj) :
    o ∈ replies P id ks ↔ o ∈ replies Q id ks := by
  rw [reply_iff, reply_iff]
  constructor
  · rintro ⟨f, hf, hk, hi, ho⟩
    exact ⟨f, (same f hk hi).mp hf, hk, hi, ho⟩
  · rintro ⟨f, hf, hk, hi, ho⟩
    exact ⟨f, (same f hk hi).mpr hf, hk, hi, ho⟩

end Subject

def PathResolution : Prop :=
  ∀ (m : Bootstrap.Mapping) (fts : List (String × List Words)),
    (routes (m.pages fts)).map Route.advertised = navRows (m.pages fts) ∧
    ((routes (m.pages fts)).map (rowFor m fts (shared m fts))).map headO =
      (routes (m.pages fts)).map (fun r => routeKey r.table r.fixed.length) ∧
    (∀ db caller name xs extra,
      evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
        atKeyP (.q [routeKey name xs.length, plans m fts])) ∧
    ((navRows (m.pages fts)).length < 2 ^ 62 → ∀ db caller name xs extra,
      evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
        some (.q (((routes (m.pages fts)).filter fun r => r.table == name && r.fixed.length == xs.length).map
          (rowFor m fts (shared m fts)))))

/-- The navigation map, its resolver and the subsequent subject probes. -/
structure RouteResolution : Prop where
  path : PathResolution
  browsing : Bootstrap.Browsing
  independent : ∀ m fts db db' caller caller' name (xs ys extra extra' : List Obj), xs.length = ys.length →
    evF (matchF m fts) (.q [db, caller, .q (.q (.a name :: xs) :: extra)]) =
      evF (matchF m fts) (.q [db', caller', .q (.q (.a name :: ys) :: extra')])
  probes : ∀ ks db id,
    subjectRowsF ks = .comp (.prim "app:roles") (.pair (.sel 1) (subjectProbesF ks)) ∧
    evF (.pair (.sel 1) (subjectProbesF ks)) (.q [db, .a id]) =
      some (.q [db, .q (ks.map (Subject.probe id))]) ∧
    (ks.map (Subject.probe id)).length = ks.length
  reader : ∀ ix, readRolesF ix = .comp (.prim "dedup") (.comp (.prim "concat")
    (.comp (.alpha (Subject.roleQueryF ix)) (.prim "distl")))
  sql : ∀ ix db id ks (sql : String → String), (∀ k ∈ ks, ∃ rest,
    atKeyP (.q [RoleRead.roleObj (k, 1), ix]) = some (.q (.q [RoleRead.roleObj (k, 1), .a (sql k)] :: rest))) →
      Subject.Arguments ix db id ks sql
  tag : ∀ P id k, evF Subject.tagF (.q [.a k, .q ((Subject.batch P id k).map fun f => row f.2)]) =
    some (popObj (Subject.batch P id k))
  collect : ∀ P id ks, evF RoleRead.collectF (.q (ks.map fun k => popObj (Subject.batch P id k))) =
    some (.q (Subject.replies P id ks))
  locality : ∀ P Q id ks, (∀ f : Fact, f.1 ∈ ks → f.2.head? = some id → (f ∈ P ↔ f ∈ Q)) →
    ∀ o, o ∈ Subject.replies P id ks ↔ o ∈ Subject.replies Q id ks

theorem routeResolution : RouteResolution where
  path := fun m fts => ⟨routes_advertised _, plan_keys m fts, match_key m fts, match_exact m fts⟩
  browsing := Bootstrap.browsing
  independent := match_independent
  probes := Subject.requests
  reader := Subject.reader
  sql := Subject.arguments
  tag := Subject.tag_batch
  collect := Subject.collect
  locality := Subject.local_replies

end Core.Serve.Resource
