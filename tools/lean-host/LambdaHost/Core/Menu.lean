import LambdaHost.Core.Access
import LambdaHost.Core.GuardRuns
import LambdaHost.Core.KeyedCost
/-
THE COMMANDS A REPRESENTATION OFFERS. Definition 8 of the paper says which controls a caller may take on an entity: a
Transition out of the Status the entity stands in, where the fact that fires it has a role the entity plays, where every
guard is met, and where the store says that the caller may. The verb actions answers exactly those that have an address
(actionsF_run, mem_menu), each with the address to submit it to, in the order of their names. An address is one a submit
can name without doubt: a Transition and an event of one step alone, on an entity that has a page (mem_routes).

It is said of the verb as it is served, over ⟨database, caller, ⟨id⟩⟩ or, from a page, with the page's collection beside
the id, under the mu, and of a store that answers its statements.
-/
namespace Core.Serve.Commands
open Mu Algebra Publication Reach Guard

/-! ## Who may fire a route -/

/-- The names a collection is granted by: its own, the noun it is spoken by where that is written otherwise, and of the
pages of a fact type read from another role that of the fact type and of the object type whose table holds it. -/
def spelled (tops : List (String × String)) (t : String) (turned : List Bootstrap.Turned := []) : List String :=
  let spaced := tops.filterMap fun (noun, top) => if noun.replace " " "" == top then some (top, noun) else none
  let nouns := Std.HashMap.ofList spaced
  let across := turned.flatMap fun c => (c.own :: c.holder.toList.flatMap fun h => h :: nouns[h]?.toList).map
      (c.name, ·)
  t :: ((spaced ++ across).filter (·.1 == t)).map (·.2)

/-- Whether there are few enough of them to be found by the collection. -/
def FewNames (tops : List (String × String)) (turned : List Bootstrap.Turned) : Prop :=
  let spaced := tops.filterMap fun (noun, top) => if noun.replace " " "" == top then some (top, noun) else none
  let nouns := Std.HashMap.ofList spaced
  let across := turned.flatMap fun c => (c.own :: c.holder.toList.flatMap fun h => h :: nouns[h]?.toList).map
      (c.name, ·)
  (spaced ++ across).length < 2 ^ 62

theorem few_names {tops : List (String × String)} (few : tops.length < 2 ^ 62) : FewNames tops [] := by
  simp only [FewNames, List.flatMap_nil, List.append_nil]
  exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) few

/-- Whether the caller may fire a route: where anything is free, or where the collection may be read, and the event may
be created by a grant of its own or, where nobody has one, by the collection's. -/
def Scope.allows (s : Scope) (tops : List (String × String)) (r : Route) : Bool :=
  s.free || ((spelled tops r.table).any s.read.contains && ([r.k].any s.create.contains ||
    (![r.k].any s.createNamed.contains && (spelled tops r.table).any s.create.contains)))

/-- **A route is allowed exactly where the store grants it**: where nothing governs who may, or to a caller it knows
whom it grants the reading of the collection and the event, by a grant of the event itself or, where nobody has one, of
the collection's creating. -/
theorem allows_iff {defs : Defs} {reg : Reg} {m : Bootstrap.Mapping} {fts : NavPolicy.Types} {ik who : String}
    {db : Obj} {P : List Fact} {places : List ((String × String) × List NavPolicy.Request)} {place : String × String}
    {governed known : Bool} {ps : List (String × String × String)}
    (store : Policed defs reg m fts ik db P who places place governed known ps) {tops : List (String × String)}
    {r : Route} : (scopeOf governed known ps).allows tops r = true ↔ ¬ Governed P ik ∨
      (who ≠ "" ∧ (NavPolicy.auth, [who]) ∈ P) ∧
      (∃ t ∈ spelled tops r.table, ∃ raw, (raw, t, "read") ∈ spellingsAt places place ∧
        NavPolicy.allowed P who "read" raw) ∧
      NavPolicy.projected (spellingsAt places place) P who "create" r.k
        (∃ t ∈ spelled tops r.table, ∃ raw, (raw, t, "create") ∈ spellingsAt places place ∧
          NavPolicy.allowed P who "create" raw) := by
  rw [← store.governed, ← store.known]
  cases governed with
  | false => simp [scopeOf, Scope.allows]
  | true =>
    cases known with
    | false => simp [scopeOf, Scope.allows]
    | true =>
      have shared : ∀ (ts : List String) (op : String), ts.any (flagged ps "allow" op).contains = true ↔
          ∃ t ∈ ts, ∃ raw, (raw, t, op) ∈ spellingsAt places place ∧ NavPolicy.allowed P who op raw := by
        intro ts op
        simp only [List.any_eq_true, List.contains_iff_mem, flagged_iff, (store.granted op _).1]
      have reserved : [r.k].any (flagged ps "specific" "create").contains = true ↔
          ∃ raw, (raw, r.k, "create") ∈ spellingsAt places place ∧ NavPolicy.specific P "create" raw := by
        simp only [List.any_eq_true, List.contains_iff_mem, flagged_iff, (store.granted "create" _).2,
          List.mem_singleton, exists_eq_left]
      simp only [scopeOf, ↓reduceIte, Scope.allows, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', not_true_eq_false, false_or, true_and, ← Bool.not_eq_true, shared, reserved,
        List.mem_singleton, exists_eq_left, NavPolicy.projected, and_comm (a := ¬ _)]

theorem names_ev {tops : List (String × String)} {turned : List Bootstrap.Turned} (few : FewNames tops turned)
    {n : Form}
    {x : Obj} {t : String} (hn : evF n x = some (.a t)) :
    evF (names tops n turned) x = some (atoms (spelled tops t turned)) := by
  unfold names spelled
  unfold FewNames at few
  dsimp only at few ⊢
  revert few
  generalize List.filterMap _ tops = spaced
  generalize spaced ++ _ = L
  intro few
  have found := Reach.keyed_find L (fun d => .a d.1) (fun d => [.a d.2]) few (.a t)
  show evF (.comp (.prim "apndl") (.pair n (.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key")
    (.pair n (.const (Sql.keyed (L.map fun d => .q [.a d.1, .a d.2])))))))) x = _
  rw [evF_comp, evF_pair, hn, Option.bind_some, evF_comp, evF_comp, evF_pair, hn, Option.bind_some, evF_const,
    Option.bind_some, Option.bind_some, evF_prim, found, Option.bind_some,
    each_ev (enc := fun d : String × String => Obj.q [.a d.1, .a d.2]) (out := fun d => Obj.a d.2) fun _ _ => rfl,
    Option.bind_some, Option.bind_some, evF_prim, prim_apndl, atoms, List.map_cons, List.map_map]
  simp only [beq_atoms]
  rfl

/-! ## Which addresses there are -/

/-- The routes of a page: of its collection, or, asked of no page, all. -/
def chosen (A : App) (table : String) : List Route :=
  (routes A).filter fun r => table.isEmpty || r.table == table

/-- What the store is asked of them, each Transition with its event. -/
def probed (A : App) (table : String) : String :=
  if ("" :: (routes A).map (·.table)).contains table then
    (Lean.toJson ((chosen A table).map fun r => [r.tr, r.k])).compress
  else "[]"

theorem menus_ev {A : App} (few : ("" :: (routes A).map (·.table)).eraseDups.length < 2 ^ 62) {key : Form} {x : Obj}
    {t : String} (hk : evF key x = some (.a t)) :
    evF (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const (.q [.q [], .a "[]"])) (.comp (.sel 2) (.sel 1)))
      (.comp (.prim "theta:at_key") (.pair key (.const (menus A))))) x =
      some (.q [.q ((chosen A t).map Route.obj), .a (probed A t)]) := by
  let ts := ("" :: (routes A).map (·.table)).eraseDups
  let page := fun t => Obj.q [.q ((chosen A t).map Route.obj),
    .a (Lean.toJson ((chosen A t).map fun r => [r.tr, r.k])).compress]
  have found := Reach.keyed_find ts Obj.a (fun t => [page t]) few (.a t)
  rw [evF_comp, evF_comp, evF_pair, hk, Option.bind_some, evF_const, Option.bind_some, Option.bind_some, evF_prim,
    show menus A = Sql.keyed (ts.map fun t => .q [.a t, page t]) from rfl, found, Option.bind_some]
  simp only [beq_atoms]
  have there : (∃ u, u ∈ ts.filter (· == t)) ↔ ("" :: (routes A).map (·.table)).contains t = true := by
    simp only [ts, List.mem_filter, List.mem_eraseDups, beq_iff_eq, List.contains_iff_mem, exists_eq_right]
  cases hl : ts.filter (· == t) with
  | nil =>
    have not_ : ("" :: (routes A).map (·.table)).contains t = false := by
      rw [← Bool.not_eq_true, ← there, hl]; simp
    have none : chosen A t = [] := by
      refine List.filter_eq_nil_iff.mpr fun r hr => ?_
      rw [List.contains_eq_mem, decide_eq_false_iff_not] at not_
      have n1 : t ≠ "" := fun e => not_ (e ▸ .head _)
      have n2 : r.table ≠ t := fun e => not_ (.tail _ (List.mem_map.mpr ⟨r, hr, e⟩))
      simp [String.isEmpty_iff, n1, n2]
    rw [none, probed, not_]
    rfl
  | cons u us =>
    obtain rfl : u = t := by
      have := (List.mem_filter.mp (hl ▸ List.mem_cons_self .. : u ∈ ts.filter (· == t))).2
      simpa using this
    rw [probed, there.mp ⟨u, hl ▸ List.mem_cons_self ..⟩]
    rfl

/-! ## The order of a menu -/

/-- What a menu says of a route: the Transition, the event, the instance's role in it, the Status it leads to, the
address to submit it to, and what the submission must fill. -/
def Route.action (id : String) (r : Route) : Obj := .q [.q [.a "transition", .a r.tr], .q [.a "fact type", .a r.k],
  .q [.a "role", .n r.pos], .q [.a "to", .a r.dst],
  .q [.a "submit", .q [.a "submit", .a r.table, .a id, .a r.tr]],
  .q [.a "fields", .q (r.fields.map fun f => .q [.a f.1, .a f.2])]]

/-- Routes by the names of their Transitions. -/
def byName (a b : Route) : Bool := compare a.tr b.tr != .gt

theorem ordered_run {defs : Defs} {reg : Reg} (hB : OnBase defs) (id : String) (rs : List Route)
    (few : rs.length < 2 ^ 62) :
    Ans defs reg orderActionsF (.q (rs.map (Route.action id))) (.q ((DS.isort byName rs).map (Route.action id))) := by
  have hd := hB.coreDefs
  let enc := fun r : Route => Obj.q [.a r.tr, r.action id]
  have sort : Ans defs reg (.prim "rmap:msort") (.q (rs.map enc)) (.q ((DS.isort byName rs).map enc)) := by
    show Den defs reg (.s "rmap:msort") (Obj.q (rs.map enc)).toV = some (Obj.q ((DS.isort byName rs).map enc)).toV
    rw [toV_q, toV_q, List.map_map, List.map_map, ← DS.isort_map (le := byName) (le' := leV) (Obj.toV ∘ enc)
      fun _ _ => by simp [leV, keyS, byName, enc, Obj.toV, Obj.toVL]]
    refine Den_msort hB.dedupDefs (fun v => V.s (keyS v)) leV _ ?_ (by simp [Small]; omega)
      (fun a b h => DS.leS_tot (keyS a, 0, .n 0) (keyS b, 0, .n 0) h)
      (fun a b c h₁ h₂ => DS.leS_trans (keyS a, 0, .n 0) (keyS b, 0, .n 0) (keyS c, 0, .n 0) h₁ h₂)
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [enc, keyS, select, Obj.toV, Obj.toVL], by simp [enc, keyS, select, Obj.toV, Obj.toVL], ?_⟩
    rw [Den_le_s hB.dedupDefs]; rfl
  exact .comp hd (.comp hd (.pure hd rfl (each_ev fun _ _ => rfl)) sort) (.pure hd rfl (each_ev fun _ _ => rfl))

/-! ## What is offered -/

/-- Whether a route is offered of an instance: it is of the machine's type, may take the Transition and stands in the
Status it leaves; the event is not one that names who fires it, and the instance has not passed the Transition; the
caller may; and the event's guards are met. -/
def Route.offered (A : App) (P : List Fact) (s : Scope) (bs : List String) (id : String) (r : Route) : Bool :=
  ((decide ((A.ik, [id, r.ty]) ∈ P) && (decide ((may, [id, r.tr]) ∈ P) && decide ((A.cur, [id, r.src]) ∈ P))) &&
    (!(bs.contains r.tr || decide ((A.passed, [id, r.tr]) ∈ P)) && s.allows A.pl.tops r)) &&
    permits P r.tr (r.k, [id])

/-- The menu of an instance. -/
def menu (A : App) (P : List Fact) (s : Scope) (bs : List String) (id table : String) : List Route :=
  DS.isort byName ((chosen A table).filter (·.offered A P s bs id))

/-- The fact types a menu reads of the instance. -/
def told (A : App) : List String := [may, A.cur, A.ik, A.passed].filter A.names.contains

/-- What a menu needs of the app, which the compile decides (App.offersReady). -/
structure Ready (A : App) (one : List Obj) (w : String → Option Nat) : Prop where
  routes : (routes A).length < 2 ^ 62
  views : ("" :: (Commands.routes A).map (·.table)).eraseDups.length < 2 ^ 62
  tops : A.pl.tops.length < 2 ^ 62
  told : (told A).Nodup
  firsts : ∀ k ∈ A.names, (statement one (Subject.roleO (k, 1))).isSome
  guards : attaches ∈ A.names → (statement one (Subject.roleO (attaches, 2))).isSome ∧ w attaches = some 2

def App.offersReady (A : App) (one : List Obj) (w : String → Option Nat) : Bool :=
  let s := stated one
  decide ((routes A).length < 2 ^ 62 ∧ ("" :: (routes A).map (·.table)).eraseDups.length < 2 ^ 62 ∧
    A.pl.tops.length < 2 ^ 62 ∧ (told A).Nodup) && phrased one &&
    (A.names.all fun k => s.contains (DS.vt (Subject.roleO (k, 1)))) &&
    (!A.names.contains attaches || (s.contains (DS.vt (Subject.roleO (attaches, 2))) && decide (w attaches = some 2)))

private theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (_root_.guard p : Option Unit) = some u ↔ p := by
  unfold _root_.guard
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨(nomatch ·), fun e => absurd e h⟩

/-- **An address is one a submit can name without doubt**: a step of a machine whose event and whose Transition are no
other step's, on an object type with a page of its own for each instance, of a fact type that can be entered and has no
sealed value; its fields are the event's other roles. -/
theorem mem_routes {A : App} {r : Route} : r ∈ routes A ↔ ∃ m ∈ A.ms, ∃ st ∈ m.steps, ∃ cs ks ns,
    ((A.ms.flatMap (·.steps)).filter (·.k == st.k)).length = 1 ∧
    ((A.ms.flatMap (·.steps)).filter (·.tr == st.tr)).length = 1 ∧
    A.pl.tops.lookup m.ty = some r.table ∧ A.tabs.lookup r.table = some (cs, ks) ∧
    (navPaths r.table cs ks).any (·.2 == "item") = true ∧ A.fts.lookup st.k = some ns ∧
    A.P.contains (st.k, ns.length) = true ∧ ns.any A.sealed.contains = false ∧
    r = { tr := st.tr, k := st.k, pos := st.pos, dst := st.dst, table := r.table, ty := m.ty, src := st.src,
          fields := ns.zipIdx.filterMap fun (n, i) => if i + 1 == st.pos then none else some (toString (i + 1), n)
          } := by
  simp only [routes, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, st, hst, h⟩
    refine ⟨m, hm, st, hst, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨_, ⟨h1, h2⟩, table, h3, ⟨cs, ks⟩, h4, _, h5, ns, h6, _, ⟨h7, h8⟩, h⟩ := h
    obtain rfl := Option.some.inj h
    exact ⟨cs, ks, ns, h1, h2, h3, h4, h5, h6, h7, h8, by simp⟩
  · rintro ⟨m, hm, st, hst, cs, ks, ns, h1, h2, h3, h4, h5, h6, h7, h8, h⟩
    refine ⟨m, hm, st, hst, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.pure_def, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true']
    exact ⟨(), ⟨h1, h2⟩, r.table, h3, (cs, ks), h4, (), h5, ns, h6, (), ⟨h7, h8⟩, by simpa using h.symm⟩

private theorem kept_sub {α β : Type} {f : α → Option β} {p : β → String} {q : α → String}
    (h : ∀ a b, f a = some b → p b = q a) : ∀ l : List α, ((l.filterMap f).map p).Sublist (l.map q)
  | [] => .slnil
  | a :: l => by
    rw [List.filterMap_cons, List.map_cons]
    cases hf : f a with
    | none => exact (kept_sub h l).cons _
    | some b =>
      rw [List.map_cons, h a b hf]
      exact (kept_sub h l).cons_cons _

/-- No Transition has two addresses. -/
theorem routes_once (A : App) : ((routes A).map (·.tr)).Nodup := by
  have sub : ((routes A).map (·.tr)).Sublist ((A.ms.flatMap (·.steps)).map (·.tr)) := by
    rw [routes, List.map_flatMap, List.map_flatMap]
    generalize (A.ms.flatMap (·.steps)) = steps
    induction A.ms with
    | nil => exact .slnil
    | cons m ms ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      refine .append (kept_sub (fun st r h => ?_) m.steps) ih
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
      rw [← Option.some.inj h]
  refine List.nodup_iff_count.mpr fun t => ?_
  by_cases ht : t ∈ (routes A).map (·.tr)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    obtain ⟨m, _, st, _, cs, ks, ns, _, once, _, _, _, _, _, _, hr⟩ := mem_routes.mp hr
    refine Nat.le_trans (sub.count_le _) (Nat.le_of_eq ?_)
    rw [List.count, List.countP_map, List.countP_eq_length_filter, show r.tr = st.tr from congrArg Route.tr hr]
    exact once
  · rw [List.count_eq_zero.mpr ht]
    exact Nat.zero_le _

/-- **A menu offers exactly the admissible Transitions** (Definition 8 (i)): the routes of the page whose instance is of
the machine's type, stands in the Status the Transition leaves and may take it by the forecast; whose event names no
role that says who fires it; that the instance has not passed; that the caller has a grant for; and whose guards are
met by the instance. -/
theorem mem_menu {A : App} {P : List Fact} {s : Scope} {bs : List String} {id table : String} {r : Route} :
    r ∈ menu A P s bs id table ↔ r ∈ routes A ∧ (table = "" ∨ r.table = table) ∧
      (A.ik, [id, r.ty]) ∈ P ∧ (may, [id, r.tr]) ∈ P ∧ (A.cur, [id, r.src]) ∈ P ∧ r.tr ∉ bs ∧
      (A.passed, [id, r.tr]) ∉ P ∧ s.allows A.pl.tops r = true ∧ permits P r.tr (r.k, [id]) = true := by
  rw [menu, (DS.isort_perm _).mem_iff]
  simp only [chosen, Route.offered, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, String.isEmpty_iff,
    List.contains_eq_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨h1, h2⟩, ⟨⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8⟩, h9⟩

/-- Each Transition once, and in the order of their names. -/
theorem menu_order (A : App) (P : List Fact) (s : Scope) (bs : List String) (id table : String) :
    ((menu A P s bs id table).map (·.tr)).Nodup ∧
      (menu A P s bs id table).Pairwise fun a b => a.tr ≤ b.tr := by
  constructor
  · refine ((DS.isort_perm _).map _).nodup_iff.mpr ?_
    exact (((List.filter_sublist).trans List.filter_sublist).map _).nodup (routes_once A)
  · have := DS.isort_sorted (le := byName) (fun a b h => DS.leS_tot (a.tr, 0, .n 0) (b.tr, 0, .n 0) h)
      (fun a b c h₁ h₂ => DS.leS_trans (a.tr, 0, .n 0) (b.tr, 0, .n 0) (c.tr, 0, .n 0) h₁ h₂)
      ((chosen A table).filter (·.offered A P s bs id))
    refine this.imp fun h => ?_
    simpa [byName, DS.cmp_le] using h

section
variable {defs : Defs} {reg : Reg} (hB : OnBase defs)
  {one many whole : List Obj} {quote : String → String} {db : Obj} {w : String → Option Nat} {P : List Fact}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
include hB

/-- **actions answers the menu of the instance**, over what the store holds, what it says of the caller and which of the
events name who fires them. -/
theorem actionsF_run (h : Answered defs reg one many whole quote db w (· ∈ P) role all) (few : Few role) {A : App}
    (ready : Ready A one w) (mapped : ∀ f ∈ P, f.1 ∈ A.names) {m : Bootstrap.Mapping} {fts : NavPolicy.Types}
    {who : String} (id : String) (page : Option String) {s : Scope} {bs : List String}
    (scope : Ans defs reg (.prim "app:access") (.q [db, .a who, .q [.a "actions", .a (page.getD "")]]) s.obj)
    (blocks : Ans defs reg (.prim "sqlite:query")
      (.q [db, .a (NavPolicy.blocked m fts), .q [.a (probed A (page.getD ""))]]) (.q (bs.map fun b => row [b]))) :
    Ans defs reg (actions m fts A) (.q [db, .a who, .q (.a id :: page.toList.map .a)])
      (.q ((menu A P s bs id (page.getD "")).map (Route.action id))) := by
  have hd := hB.coreDefs
  have hq : DedupSpec defs reg := dedupSpec hB.dedupDefs
  let t := page.getD ""
  let cs := chosen A t
  let X := Obj.q [db, .a who, .q (.a id :: page.toList.map .a)]
  let Y := Obj.q [X, .q [.q (cs.map Route.obj), .a (probed A t)]]
  have hint : evF (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3))) (.const (.a "")) (argF 2)) X =
      some (.a t) := by cases page <;> rfl
  -- what is read of the instance
  let seen := ddS (((told A).map (·, 1)).flatMap (Subject.rowsAt role id))
  have known : ∀ k ∈ told A, k ∈ A.names := fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2
  have instance_ : Ans defs reg (subjectRowsF (told A)) (.q [db, .a id]) (popObj seen) := by
    refine .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.pure (v := .q (((told A).map (·, 1)).map
      (Subject.probeO id))) hd ?_ ?_)) (Subject.readRolesF_all hd hq h id _ (fun r hr => ?_) ?_)
    · generalize told A = ks
      rw [subjectProbesF]
      induction ks with
      | nil => rfl
      | cons k ks ih => simp only [List.map_cons, listF, Form.usesDedup, ih]; rfl
    · rw [subjectProbesF, evF_listF, List.map_map]
      have : ∀ ks : List String, (ks.map fun k => Form.pair (.const (.q [.a k, .n 1])) (.sel 2)).mapM
          (evF · (.q [db, .a id])) = some (ks.map fun k => Subject.probeO id (k, 1)) := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k ks ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
      exact (congrArg (Option.map Obj.q) (this _)).trans rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact ⟨Nat.one_pos, ready.firsts k (known k hk)⟩
    · have := few ((told A).map fun k => ((k, 1), id)) (List.Pairwise.map _ (fun a b h => by simpa using h) ready.told)
      simpa only [List.flatMap_map] using Nat.lt_trans this (by decide : 2 ^ 30 < 2 ^ 62)
  have mem_seen : ∀ k ∈ [may, A.cur, A.ik, A.passed], ∀ v, (k, [id, v]) ∈ seen ↔ (k, [id, v]) ∈ P := by
    intro k hk v
    simp only [seen, mem_ddS, List.flatMap_map, List.mem_flatMap, Subject.mem_rowsAt h.heldAt]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun hf => ⟨k, List.mem_filter.mpr ⟨hk, List.contains_iff_mem.mpr (mapped _ hf)⟩, hf,
      rfl, rfl⟩⟩
  -- the guards of the routes
  obtain ⟨D, declared, size, covers⟩ := declarationsF_run hd hq h few (names := A.names) ready.guards
    (fun hr => ready.firsts _ hr) mapped (cs.map (·.tr)) (((List.filter_sublist).map _).nodup (routes_once A))
  let C := Obj.q [popObj seen, .a id, s.obj, atoms bs, db, popObj D]
  let y := fun r : Route => Obj.q [C, r.obj]
  refine .comp hd (u := Y) (.pure hd rfl (by
    rw [evF_pair, evF_prim, prim_id, Option.bind_some]
    exact (congrArg (·.bind fun v => some (Obj.q [X, v])) (menus_ev ready.views hint)).trans rfl))
        (.when (b := cs.isEmpty) hd rfl (by
    show prim "null" (.q (cs.map Route.obj)) = _
    rw [prim_null, List.isEmpty_map]) (fun he => ?_) fun _ => ?_)
  · rw [menu, show chosen A (page.getD "") = [] from List.isEmpty_iff.mp he]
    exact .const hd
  refine .comp hd (u := .q ((cs.filter (·.offered A P s bs id)).map (Route.action id)))
    (.comp hd (u := .q ((cs.filter (·.offered A P s bs id)).map y))
      (.comp hd (u := .q (cs.map y)) (.comp hd (u := .q [C, .q (cs.map Route.obj)]) (.pair hd ?context
        (.pure hd rfl rfl)) (.pure hd rfl (by rw [evF_prim, prim_distl, List.map_map]; rfl))) (filter_run hd ?test))
      (.pure hd rfl (each_ev (out := Route.action id) fun r _ => rfl))) (ordered_run hB id _ ?_)
  case context =>
    have facts : Ans defs reg (.comp (.comp (subjectRowsF (told A)) (.pair dbF (argF 1))) (.sel 1)) Y (popObj seen) :=
      .comp hd (.pure (v := X) hd rfl rfl) (.comp hd (.pure (v := .q [db, .a id]) hd rfl rfl) instance_)
    refine .cons hd facts (.cons hd (.pure (v := .a id) hd rfl rfl) (.cons hd (.comp hd (.pure (v := X) hd rfl rfl)
      (.comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.pure (v := .a who) hd rfl rfl)
        (.cons hd (.pair hd (.const hd) (.pure hd rfl hint)) (.nil hd)))) scope)) (.cons hd ?_ (.cons hd
          (.pure (v := db) hd rfl rfl) (.cons hd ?_ (.nil hd))))))
    · exact .comp hd (.comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.const hd) (.cons hd
        (.cons hd (.pure (v := .a (probed A t)) hd rfl rfl) (.nil hd)) (.nil hd)))) blocks)
          (.pure hd rfl (each_ev fun b _ => rfl))
    · refine .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.pure (v := atoms (cs.map (·.tr))) hd rfl ?_)) declared
      show evF (.alpha (.sel 1)) (.q (cs.map Route.obj)) = _
      rw [atoms, List.map_map]
      exact each_ev fun _ _ => rfl
  case test =>
    intro r hr
    have at_ : ∀ (k : String), k ∈ [may, A.cur, A.ik, A.passed] → ∀ {f : Form} {v : String}, evF f (y r) = some (.a v) →
        evF (.comp (.prim "member") (.pair (listF [.const (.a k), .comp (.sel 2) (.sel 1), f])
          (.comp (.sel 1) (.sel 1)))) (y r) = some (tv (decide ((k, [id, v]) ∈ P))) := by
      intro k hk f v hv
      rw [ev_held (h := (k, [id, v])) (fs := seen) (by
        rw [evF_listF]
        simp only [List.mapM_cons, List.mapM_nil, hv]
        rfl) rfl]
      simp only [mem_seen k hk]
    have target := names_ev (few_names ready.tops) (n := .comp (.sel 5) (.sel 2)) (x := y r) (t := r.table) rfl
    have trigger : evF (listF [.comp (.sel 2) (.sel 2)]) (y r) = some (atoms [r.k]) := rfl
    have allowed := ev_or (x := y r) (a := s.free)
      (f := .comp (.prim "eq") (.pair (.comp (.sel 1) (.comp (.sel 3) (.sel 1))) (.const (.a "T"))))
      (by rw [evF_comp, show evF (.pair (.comp (.sel 1) (.comp (.sel 3) (.sel 1))) (.const (.a "T"))) (y r) =
            some (.q [.a (if s.free then "T" else "F"), .a "T"]) from rfl, Option.bind_some, evF_prim, prim_eq]
          cases s.free <;> rfl)
      (ev_and (ev_shared target (g := .comp (.sel 2) (.comp (.sel 3) (.sel 1))) (ts := s.read) rfl)
        (ev_or (ev_shared trigger (g := .comp (.sel 3) (.comp (.sel 3) (.sel 1))) (ts := s.create) rfl)
          (ev_and (ev_not (ev_shared trigger (g := .comp (.sel 5) (.comp (.sel 3) (.sel 1))) (ts := s.createNamed) rfl))
            (ev_shared target (g := .comp (.sel 3) (.comp (.sel 3) (.sel 1))) (ts := s.create) rfl))))
    have applies := ev_and
      (ev_and (at_ A.ik (by simp) (f := .comp (.sel 7) (.sel 2)) (v := r.ty) rfl)
        (ev_and (at_ may (by simp) (f := .comp (.sel 1) (.sel 2)) (v := r.tr) rfl)
          (at_ A.cur (by simp) (f := .comp (.sel 8) (.sel 2)) (v := r.src) rfl)))
      (ev_and (ev_not (ev_or (ev_among (f := .comp (.sel 1) (.sel 2)) (g := .comp (.sel 4) (.sel 1)) (s := r.tr)
          (ss := bs) (x := y r) rfl rfl)
        (at_ A.passed (by simp) (f := .comp (.sel 1) (.sel 2)) (v := r.tr) rfl))) allowed)
    refine .when hd rfl applies (fun hb => ?_) fun hb => ?_
    · rw [show r.offered A P s bs id = permits P r.tr (r.k, [id]) from
        (congrArg (· && permits P r.tr (r.k, [id])) hb).trans (Bool.true_and _)]
      exact .comp hd (.pure (v := .q [db, popObj D, .a r.tr, Fact.obj (r.k, [id])]) hd rfl rfl)
        (offeredF_run hd hq h few ready.firsts mapped size (covers _ (List.mem_map_of_mem hr)) (r.k, [id]) (by simp))
    · rw [show r.offered A P s bs id = false from
        (congrArg (· && permits P r.tr (r.k, [id])) hb).trans (Bool.false_and _)]
      exact .const hd
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) ready.routes)

end
end Core.Serve.Commands

namespace Core.Serve.Commands
open Mu Algebra Publication Reach

/-- What is proved of the commands a representation offers. -/
structure Offering (reg : Reg) : Prop where
  /-- actions answers the menu of the instance -/
  menu : ∀ defs, type_of% (@actionsF_run defs reg)
  /-- which holds exactly the admissible Transitions that have an address -/
  admissible : type_of% @mem_menu
  /-- an address names one step -/
  address : type_of% @mem_routes
  /-- each Transition stands once, in the order of their names -/
  order : type_of% @menu_order
  /-- who may is what the store grants -/
  who : Authorizing reg
  allowed : ∀ defs, type_of% (@allows_iff defs reg)

theorem offering (reg : Reg) : Offering reg :=
  ⟨fun defs => @actionsF_run defs reg, mem_menu, mem_routes, menu_order, authorizing reg,
    fun defs => @allows_iff defs reg⟩

end Core.Serve.Commands
