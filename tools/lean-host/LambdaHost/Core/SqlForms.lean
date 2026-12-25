import LambdaHost.Core.KeyedCost
import LambdaHost.Core.JoinForm
import LambdaHost.Core.Rebuild
/-
WHAT THE STORE IS ASKED BY THE FORMS AN APP IS SERVED. An app's whole fact types are read by three of its definitions,
each over the plan table, the statements of each fact type (planRowsIn), keyed by name:

  app:read_sql     fact types to each with the statement reading its rows                          (evF_readSql)
  app:read         a fact type to what the database answers its read statement                     (Den_readF)
  app:load         fact types to each with what the database answers its read statement            (Den_loadF)

Each is said of the mu over every table that extends lambda/base's definitions (readSql_mu), where what the database
answers is the registered sqlite:query's (Den_readF, Den_loadF), which the host gives. planTable is the plan table of an
app's mapping (statements_table): a fact type's statements are planIn's, but that a membership is read from its view and
put in and dropped from the kept rows. What puts and drops facts finds its statements by their names (Core.PutSteps).
-/
namespace Core.Sql
open Mu Algebra
open Keyed (headO keyed_find)

/-! ## The plan table, keyed by fact type -/

/-- A fact type's row of the plan table. -/
def planO (x : String × Plan) : Obj := .q [.a x.1, .a x.2.read, .a x.2.put, .a x.2.drop]

theorem planRowsIn_table (top : Verbalization.Words → Verbalization.Words) (own : String → String) (g : Grouping)
    (fts : List (String × List Verbalization.Words)) :
    planRowsIn top own g fts =
      (fts.filterMap fun x => (planIn top own g x.1 x.2).map fun p => (x.1, p)).map planO := by
  rw [planRowsIn, List.map_filterMap]
  congr 1
  funext x
  cases planIn top own g x.1 x.2 <;> rfl

/-- The statements a mapping gives each fact type, and the kept memberships beside the ones that follow from them. -/
def planTable (top : Verbalization.Words → Verbalization.Words) (own : String → String) (g : Grouping)
    (fts : List (String × List Verbalization.Words)) : List (String × Plan) :=
  (fts.filterMap fun x => (planIn top own g x.1 x.2).map fun p =>
    let w := if x.1 == Bootstrap.instances && (Bootstrap.keptPlayers g fts).isSome then
      (planIn top own g Bootstrap.kept x.2).getD p else p
    (x.1, ⟨p.read, w.put, w.drop⟩)) ++
  ((Bootstrap.keptPlayers g fts).toList.map (Bootstrap.kept, ·)).filterMap fun x =>
    (planIn top own g x.1 x.2).map fun p => (x.1, p)

/-- The rows an app's index of statements is made of are that table's. -/
theorem statements_table (top : Verbalization.Words → Verbalization.Words) (own : String → String) (g : Grouping)
    (u : List (String × List Nat)) (fts : List (String × List Verbalization.Words))
    (independents extra : List Verbalization.Words) (links : List (Verbalization.Words × Verbalization.Words)) :
    (Bootstrap.mapOf top own g u fts independents extra links).statements fts =
      (planTable top own g fts).map planO := by
  rw [Bootstrap.Mapping.statements, planTable, List.map_append]
  refine congr (congrArg _ ?_) (planRowsIn_table top own g _)
  show Bootstrap.planRows top own g fts = _
  rw [Bootstrap.planRows, List.map_filterMap]
  congr 1
  funext x
  cases planIn top own g x.1 x.2 <;> rfl

/-- The statements of the first row of a fact type's name. -/
def planAt (T : List (String × Plan)) (k : String) : Plan := (T.lookup k).getD ⟨"", "", ""⟩

theorem filter_lookup (k : String) : ∀ T : List (String × Plan),
    ((T.filter (·.1 == k)).head? = (T.lookup k).map fun p => (k, p)) ∧
      (T.filter (·.1 == k)).isEmpty = (T.lookup k).isNone
  | [] => ⟨rfl, rfl⟩
  | (k', p) :: T => by
    obtain ⟨ih1, ih2⟩ := filter_lookup k T
    by_cases h : k' = k
    · subst h
      simp [List.lookup]
    · have h1 : (k' == k) = false := by simpa using h
      have h2 : (k == k') = false := by simpa using fun e : k = k' => h e.symm
      simp only [List.filter_cons, h1, Bool.false_eq_true, ite_false, List.lookup, h2]
      exact ⟨ih1, ih2⟩

section forms
variable (T : List (String × Plan)) (hT : T.length < 2 ^ 62)
include hT

/-- What the plan table keyed answers of a fact type: the rows of its name, and whether there is one. -/
theorem plan_find (k : String) :
    atKeyP (.q [.a k, keyed (T.map planO)]) = some (.q ((T.filter (·.1 == k)).map planO)) ∧
      hasKeyP (.q [.a k, keyed (T.map planO)]) = some (tv (T.lookup k).isSome) := by
  obtain ⟨ix, hix, hf⟩ := keyed_find (T.map planO) (fun r hr => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, rfl⟩) (by simpa using hT)
  have hk : keyed (T.map planO) = ix := by rw [keyed, hix]; rfl
  have hfl : ((T.map planO).filter fun r => Obj.beq (headO r) (.a k)) = (T.filter (·.1 == k)).map planO := by
    rw [List.filter_map]
    rfl
  rw [hk, (hf (.a k)).1, (hf (.a k)).2, hfl]
  refine ⟨rfl, ?_⟩
  have h1 := (filter_lookup k T).2
  have h2 : ((T.map planO).any fun r => Obj.beq (headO r) (.a k)) =
      !((T.map planO).filter fun r => Obj.beq (headO r) (.a k)).isEmpty := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.mem_filter]
  rw [h2, hfl, List.isEmpty_map, h1, Option.not_isNone]

theorem evF_planF {k : String} {p : Plan} (h : T.lookup k = some p) :
    evF (planF (keyed (T.map planO))) (.a k) = some (planO (k, p)) := by
  have hh := (filter_lookup k T).1
  rw [h] at hh
  obtain ⟨rest, hr⟩ : ∃ rest, T.filter (·.1 == k) = (k, p) :: rest := by
    cases hf : T.filter (·.1 == k) with
    | nil => rw [hf] at hh; cases hh
    | cons y ys => rw [hf] at hh; cases hh; exact ⟨ys, rfl⟩
  simp only [planF, evF_comp, evF_pair, evF_prim, prim_id, evF_const, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, JoinForm.prim_atKey, (plan_find T hT k).1, hr, List.map_cons, evF_sel]
  rfl

/-- app:read_sql: each fact type with the statement reading its rows. -/
theorem evF_readSql (ks : List String) (h : ∀ k ∈ ks, (T.lookup k).isSome) :
    evF (readSqlF (keyed (T.map planO))) (.q (ks.map .a)) =
      some (.q (ks.map fun k => .q [.a k, .a (planAt T k).read])) := by
  rw [readSqlF, evF_alpha, List.mapM_map]
  rw [mapM_some _ (fun k => Obj.q [.a k, .a (planAt T k).read]) ks fun k hk => ?_]
  · rfl
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h k hk)
  simp only [Function.comp_apply, evF_pair, evF_prim, prim_id, evF_comp, evF_planF T hT hp, Option.bind_some,
    Option.pure_def, Option.bind_eq_bind, planO, evF_sel, planAt, hp, Option.getD_some]
  rfl

end forms

/-! ## Under the mu -/

section mu
variable {defs : Defs} (hB : OnBase defs) (reg : Reg) (T : List (String × Plan)) (hT : T.length < 2 ^ 62)
include hB hT

/-- What the mu answers for app:read_sql over every table that extends lambda/base's definitions. -/
theorem readSql_mu (ks : List String) (h : ∀ k ∈ ks, (T.lookup k).isSome) :
    Den defs reg (readSqlF (keyed (T.map planO))).toV (Obj.q (ks.map .a)).toV =
      some (Obj.q (ks.map fun k => .q [.a k, .a (planAt T k).read])).toV :=
  bridge_pure hB.coreDefs _ rfl _ _ (evF_readSql T hT ks h)

end mu

/-! ## What the database is asked -/

/-- What the registered sqlite:query answers a read statement of a database, with no parameter. -/
def asked (reg : Reg) (db : V) (sql : String) : Option V :=
  (reg "sqlite:query").bind fun r => (r (.q #[db, .s sql, .q #[]])).toOption

section query
variable {defs : Defs} (hB : OnBase defs) (hq : defs["sqlite:query"]? = none) (reg : Reg) (T : List (String × Plan))
  (hT : T.length < 2 ^ 62)
include hB hq

theorem Den_query (y : V) : Den defs reg (.s "sqlite:query") y =
    (reg "sqlite:query").bind fun r => (r y).toOption := by
  rw [Den_prim defs reg hq (by decide)]
  have : Mu.prim "sqlite:query" y = none := rfl
  simp only [primOr, this]
  cases reg "sqlite:query" <;> rfl

include hT

/-- app:read: a fact type to what the database answers the statement reading its rows. -/
theorem Den_readF (db : Obj) {k : String} (h : (T.lookup k).isSome) :
    Den defs reg (readF (keyed (T.map planO))).toV (Obj.q [db, .a k]).toV = asked reg db.toV (planAt T k).read := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  have hl : evF (listF [.sel 1, .comp (.sel 2) (.comp (planF (keyed (T.map planO))) (.sel 2)), .const (.q [])])
      (.q [db, .a k]) = some (.q [db, .a p.read, .q []]) := by
    simp only [evF_listF, List.mapM_cons, List.mapM_nil, evF_const, evF_comp, evF_sel, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.sub_self, Nat.reduceSub, Option.bind_some, evF_planF T hT hp, planO, Option.pure_def,
      Option.bind_eq_bind, Option.map_some]
  have hd := bridge_pure hB.coreDefs (reg := reg) _ rfl _ _ hl
  show Den defs reg (form "COMP" [.s "sqlite:query", (listF _).toV]) _ = _
  rw [Den_comp defs reg hB.baseDefs.base.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [hd, Option.bind_some, Den_query hB hq, asked, planAt, hp]
  rfl

/-- app:load: each fact type with what the database answers the statement reading its rows, and one with no statement
with none. -/
theorem Den_loadF (db : Obj) (ks : List String) :
    Den defs reg (loadF (keyed (T.map planO))).toV (Obj.q [db, .q (ks.map .a)]).toV =
      (ks.mapM fun k => (if (T.lookup k).isSome then asked reg db.toV (planAt T k).read else some (.q #[])).map
        fun rows => V.q #[.s k, rows]).map fun l => V.q l.toArray := by
  have hb := hB.baseDefs.base
  have h0 : Den defs reg (.s "distl") (Obj.q [db, .q (ks.map .a)]).toV =
      some (Obj.q ((ks.map Obj.a).map fun k => .q [db, k])).toV :=
    bridge_pure hB.coreDefs (.prim "distl") rfl _ _ (by rw [evF_prim, prim_distl])
  rw [loadF]
  show Den defs reg (form "COMP" [form "ALPHA" [_], .s "distl"]) _ = _
  rw [Den_comp defs reg hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [h0, Option.bind_some, toV_q, Den_alpha defs reg hb.alpha, List.map_map, List.map_map, List.mapM_map]
  refine congrArg (Option.map _) (congrArg (fun f => ks.mapM f) (funext fun k => ?_))
  simp only [Function.comp_apply]
  have hc : Den defs reg (Form.comp (.prim "theta:has_key") (.pair (.sel 2) (.const (keyed (T.map planO))))).toV
      (Obj.q [db, .a k]).toV = some (Core.tv (T.lookup k).isSome).toV := by
    refine bridge_pure hB.coreDefs _ rfl _ _ ?_
    simp only [evF_comp, evF_pair, evF_sel, evF_const, List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceSub,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, evF_prim]
    have hk : ∀ x, prim "theta:has_key" x = hasKeyP x := fun x => by cases x <;> simp [prim]
    rw [hk, (plan_find T hT k).2]
  have h2 : Den defs reg (.n 2) (Obj.q [db, .a k]).toV = some (.s k) := by rw [Den_sel]; rfl
  show Den defs reg (form "COND" [_, form "CONS" [.n 2, _], form "CONS" [.n 2, _]]) _ = _
  rw [Den_cond defs reg hb.cond, hc]
  cases hs : (T.lookup k).isSome with
  | true =>
    have hr := Den_readF hB hq reg T hT db hs
    simp only [readF, Form.toV] at hr
    simp only [Option.bind_eq_bind, Option.bind_some, isT_toV, holds_tv, ite_true]
    rw [Den_cons reg hb]
    simp only [List.mapM_cons, List.mapM_nil, h2, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Form.toV, hr]
    cases asked reg db.toV (planAt T k).read <;> rfl
  | false =>
    simp only [Option.bind_eq_bind, Option.bind_some, isT_toV, holds_tv, Bool.false_eq_true, ite_false]
    rw [Den_cons reg hb]
    simp only [List.mapM_cons, List.mapM_nil, h2, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      show (Form.const (.q [])).toV = form "CONST" [.q #[]] from rfl, Den_const reg hb]
    rfl

end query

/-- The forms an app reads and changes its store by ask it what the mapping says, of every table that extends
lambda/base's definitions and leaves sqlite:query to the host. -/
structure Asks : Prop where
  /-- the index they look a fact type up in holds the statements of the mapping -/
  table : type_of% @statements_table
  /-- the read statement of each fact type -/
  reads : ∀ defs (hB : OnBase defs) reg (T : List (String × Plan)) (hT : T.length < 2 ^ 62),
    type_of% (@readSql_mu defs hB reg T hT)
  /-- a fact type's rows are what the store answers its read statement -/
  read : ∀ defs (hB : OnBase defs) (hq : defs["sqlite:query"]? = none) reg (T : List (String × Plan))
    (hT : T.length < 2 ^ 62), type_of% (@Den_readF defs hB hq reg T hT)
  /-- and so for several, where one with no statement has no rows -/
  load : ∀ defs (hB : OnBase defs) (hq : defs["sqlite:query"]? = none) reg (T : List (String × Plan))
    (hT : T.length < 2 ^ 62), type_of% (@Den_loadF defs hB hq reg T hT)

theorem asks : Asks :=
  ⟨@statements_table, fun _ hB reg T hT => readSql_mu hB reg T hT,
    fun _ hB hq reg T hT => Den_readF hB hq reg T hT, fun _ hB hq reg T hT => Den_loadF hB hq reg T hT⟩

end Core.Sql
