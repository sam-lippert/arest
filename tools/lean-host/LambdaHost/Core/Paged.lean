import LambdaHost.Core.View
/-
WHAT AN ADDRESS OPENS. An address is a page's name and the values of the roles fixed so far. Of what the page's own
statement answers the reader makes the representation (read_run): a list leads to each address that has one value more,
an entity shows the facts its row keeps and leads to the pages its other facts are on, and a fact is shown whole. Where
no page has the name with so many values, where nothing stands at the address, or the entity is not held, the answer is
404 with nothing of it (Page.shown).
-/
namespace Core.Serve.Commands
open Mu Algebra Publication Reach Resource

/-- Nothing stands at the address. -/
def missed (path : List String) : Rep := ⟨"404", "error", path, [], [], [], .q []⟩

/-- A line of an entity's page: of a fact type, how it is told (0 the entity itself, 1 a fact it plays alone, 2 one with
another value, 3 a page it leads to) and the values. -/
structure Cell where
  own : String
  tag : String
  one : String
  two : String

def cellOf (r : List String) : Cell := ⟨r.getD 0 "", r.getD 1 "", r.getD 2 "", r.getD 3 ""⟩

/-- Where the addresses below a list begin: a collection says where its entries are, and a list with some values fixed
goes on from its own address. -/
def _root_.Core.Serve.Resource.Page.base (p : Page) (path : List String) : List String :=
  if p.kind = "collection" then [p.own] else path

/-- What a page shows of the rows its statement answers at an address. A row without a value says that the list is there,
and is no entry of it. -/
def _root_.Core.Serve.Resource.Page.shown (p : Page) (path : List String) (rows : List (List String)) (menu : Obj) :
    Rep :=
  if p.kind = "collection" ∨ p.kind = "prefix" ∧ rows ≠ [] then
    ⟨"200", p.kind, path, (rows.filter (!·.headD "" == "")).map fun r => (r.headD "", p.base path ++ r), p.columns, [],
      .q []⟩
  else if rows = [] then missed path
  else if p.kind = "item" then
    let cells := rows.map cellOf
    if cells.any (·.tag == "0") then
      ⟨"200", p.kind, path, (cells.filter (·.tag == "3")).map fun c => (c.one, [c.one, c.two]), p.columns,
        (cells.filter fun c => !(c.tag == "0") && !(c.tag == "3")).map fun c =>
          (c.own, [if c.tag = "1" then [c.one] else [c.one, c.two]]), menu⟩
    else missed path
  else ⟨"200", p.kind, path, [], p.columns, [(p.own, rows)], .q []⟩

/-- What stands at an address. -/
def opened (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (rows : Page → List String → List (List String))
    (menu : Obj) : List String → Rep
  | [] => ⟨"200", "root", [], (m.first fts).map fun n => (n, [n]), [], [], .q []⟩
  | name :: values => match (pages m fts).find? fun p => p.name == name && p.arity == values.length with
    | none => missed (name :: values)
    | some p => p.shown (name :: values) (rows p values) menu

/-- An entity's address has one value, a list's kind is that of an address without one or with one more to come. -/
theorem item_one {tabs : Bootstrap.Tables} {r : Resource.Route} (hr : r ∈ Resource.routes tabs) (hk : r.kind = "item") :
    r.fixed.length = 1 := by
  obtain ⟨⟨n, cs, ks⟩, _, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨⟨fixed, kind⟩, hp, rfl⟩ := List.mem_map.mp hr
  simp only at hk
  subst hk
  unfold navPaths at hp
  split at hp
  · simp at hp
    rw [hp]; rfl
  · obtain ⟨i, _, h⟩ := List.mem_map.mp hp
    have := congrArg Prod.snd h
    simp only at this
    split at this
    · exact absurd this (by decide)
    · split at this <;> exact absurd this (by decide)

/-- What the statements of the pages answer: of a list a row with a value for each address below, of an entity its
lines. -/
structure Pages (defs : Defs) (reg : Reg) (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (db : Obj)
    (rows : Page → List String → List (List String)) : Prop where
  answers : ∀ p ∈ pages m fts, ∀ values, values.length = p.arity →
    Ans defs reg (.prim "sqlite:query") (.q [db, .a p.sql, atoms values]) (.q ((rows p values).map row))
  wide : ∀ p ∈ pages m fts, ∀ values, ∀ r ∈ rows p values, r ≠ []
  lines : ∀ p ∈ pages m fts, p.kind = "item" → ∀ values, ∀ r ∈ rows p values, r.length = 4

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

private theorem missing_ev {f : Form} {x : Obj} {path : List String} (hf : evF f x = some (atoms path)) :
    evF (listF [.pair (.const (.a "status")) (.const (.a "404")), .pair (.const (.a "kind")) (.const (.a "error")),
      .pair (.const (.a "path")) f, .pair (.const (.a "links")) (.const (.q [])),
      .pair (.const (.a "columns")) (.const (.q [])), .pair (.const (.a "facts")) (.const (.q [])),
      .pair (.const (.a "actions")) (.const (.q []))]) x = some (missed path).obj := by
  simp only [evF_listF, List.mapM_cons, List.mapM_nil, evF_pair, evF_const, hf]
  rfl

/-- **What an address opens.** -/
theorem read_run {m : Bootstrap.Mapping} {fts : NavPolicy.Types} (few : (pages m fts).length < 2 ^ 62) {db : Obj}
    {who : String} {rows : Page → List String → List (List String)} (store : Pages defs reg m fts db rows) {menu : Obj}
    {path : List String} {more : List Obj}
    (offers : ∀ t e, path = [t, e] → Ans defs reg (.prim "verb:actions") (.q [db, .a who, .q [.a e, .a t]]) menu) :
    Ans defs reg (read m fts true) (.q [db, .a who, .q (atoms path :: more)]) (opened m fts rows menu path).obj := by
  let X := Obj.q [db, .a who, .q (atoms path :: more)]
  refine .when hd rfl (b := path.isEmpty) (by
    rw [evF_comp, show evF (argF 1) X = some (atoms path) from rfl, Option.bind_some, evF_prim, atoms, prim_null,
      List.isEmpty_map]) (fun he => ?_) fun he => ?_
  · rw [List.isEmpty_iff.mp he]
    refine .pure hd rfl ?_
    simp only [opened, Rep.obj, Rep.fields, List.map_map]
    rfl
  obtain ⟨name, values, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using he : path ≠ [])
  let found := (pages m fts).filter fun p => p.name == name && p.arity == values.length
  have hfound : evF (matchF m fts) X = some (.q (found.map Page.obj)) := by
    show evF (.comp (.prim "theta:at_key")
        (.pair (.comp (.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))) (argF 1))
      (.const (plans m fts)))) X = _
    have key : evF (.comp (.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))) (argF 1)) X =
        some (.q [.a name, .n values.length]) := by
      rw [evF_comp, show evF (argF 1) X = some (atoms (name :: values)) from rfl, Option.bind_some, evF_pair, evF_comp,
        show evF (.prim "tl") (atoms (name :: values)) = some (atoms values) from prim_tl _ _, Option.bind_some,
            evF_prim,
        show prim "length" (atoms values) = some (.n values.length) by rw [atoms, prim_length, List.length_map]]
      rfl
    have at_ := keyed_find (pages m fts) (fun p => routeKey p.name p.arity)
      (fun p => [.a p.kind, .q (p.columns.map .a), .a p.sql, .a p.own]) few (.q [.a name, .n values.length])
    have same : ∀ p : Page, Obj.beq (routeKey p.name p.arity) (.q [.a name, .n values.length]) =
        (p.name == name && p.arity == values.length) := by
      intro p
      rw [Bool.eq_iff_iff, DS.beq_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      simp [routeKey]
    have index : plans m fts = Sql.keyed ((pages m fts).map Page.obj) := by
      rw [plans, pages, List.map_map]; rfl
    simp only [same] at at_
    rw [index]
    rw [evF_comp, evF_pair, key, evF_const, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim]
    exact at_
  let Y := Obj.q [atoms (name :: values), .q (found.map Page.obj), X]
  refine .comp hd (.pure (v := Y) hd rfl (by
    show evF (listF [argF 1, matchF m fts, .prim "id"]) X = _
    simp only [evF_listF, List.mapM_cons, List.mapM_nil, hfound]; rfl)) (.when hd rfl (b := found.isEmpty) (by
      rw [evF_comp, show evF (.sel 2) Y = some (.q (found.map Page.obj)) from rfl, Option.bind_some, evF_prim,
          prim_null,
        List.isEmpty_map]) (fun hn => ?_) fun hn => ?_)
  · have : opened m fts rows menu (name :: values) = missed (name :: values) := by
      simp only [opened, ← List.head?_filter]
      rw [show (pages m fts).filter _ = found from rfl, List.isEmpty_iff.mp hn]
      rfl
    rw [this]
    exact .pure hd rfl (missing_ev hd rfl)
  obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil (by simpa using hn : found ≠ [])
  have hmem : p ∈ found := hp ▸ List.mem_cons_self
  obtain ⟨hin, hat⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hat
  have : opened m fts rows menu (name :: values) = p.shown (name :: values) (rows p values) menu := by
    simp only [opened, ← List.head?_filter]
    rw [show (pages m fts).filter _ = found from rfl, hp]
    rfl
  rw [this]
  let rs := rows p values
  let Z := Obj.q [atoms (name :: values), p.obj, .q (rs.map row), X]
  have hY : Y = Obj.q [atoms (name :: values), .q (p.obj :: ps.map Page.obj), X] := by simp only [Y, hp, List.map_cons]
  refine .comp hd (u := Z) (.cons hd (.pure hd rfl rfl) (.cons hd (.pure (v := p.obj) hd rfl (by rw [hY]; rfl))
    (.cons hd (.comp hd (.cons hd (.pure (v := db) hd rfl rfl)
        (.cons hd (.pure (v := .a p.sql) hd rfl (by rw [hY]; rfl))
      (.cons hd (.pure (v := atoms values) hd rfl (by
        rw [evF_comp, show evF (.sel 1) Y = some (atoms (name :: values)) from rfl, Option.bind_some, evF_prim]
        exact prim_tl _ _)) (.nil hd))))
      (store.answers p hin values hat.2.symm)) (.cons hd (.pure (v := X) hd rfl rfl) (.nil hd))))) ?_
  -- the page's rows
  have kind_ : ∀ s : String, evF (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 2)) (.const (.a s)))) Z =
      some (tv (decide (p.kind = s))) := fun s => (ev_equal (u := .a p.kind) rfl rfl).trans (by rw [beq_atoms]; rfl)
  have children : ∀ {f : Form} {below : List String}, f.usesDedup = false → evF f Z = some (atoms below) →
      Ans defs reg (listF [.pair (.const (.a "status")) (.const (.a "200")),
      .pair (.const (.a "kind")) (.comp (.sel 2) (.sel 2)), .pair (.const (.a "path")) (.sel 1),
      .pair (.const (.a "links")) (.comp
          (.alpha (.pair (.comp (.sel 1) (.sel 2)) (.comp (.prim "concat") (.prim "id"))))
        (.comp (.prim "distl") (.pair f (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq")
          (.pair (.sel 1) (.const (.a "")))))) (.sel 3))))), .pair (.const (.a "columns")) (.comp (.sel 3) (.sel 2)),
      .pair (.const (.a "facts")) (.const (.q [])), .pair (.const (.a "actions")) (.const (.q []))]) Z
      (Rep.obj ⟨"200", p.kind, name :: values, (rs.filter (!·.headD "" == "")).map fun r => (r.headD "", below ++ r),
        p.columns, [], .q []⟩) := by
    intro f below hu hf
    refine .pure hd (by simp [listF, Form.usesDedup, hu]) ?_
    have entries : evF (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq") (.pair (.sel 1) (.const (.a "")))))) (.sel 3)) Z =
        some (.q ((rs.filter (!·.headD "" == "")).map row)) := by
      rw [evF_comp, show evF (.sel 3) Z = some (.q (rs.map row)) from rfl, Option.bind_some]
      refine filter_ev fun r hr => ?_
      obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil (store.wide p hin values r hr)
      exact ev_not ((ev_equal (u := .a v) rfl rfl).trans (by rw [beq_atoms]; rfl))
    have links : evF (.comp (.alpha (.pair (.comp (.sel 1) (.sel 2)) (.comp (.prim "concat") (.prim "id"))))
        (.comp (.prim "distl") (.pair f (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq")
          (.pair (.sel 1) (.const (.a "")))))) (.sel 3))))) Z =
          some (.q (((rs.filter (!·.headD "" == "")).map fun r => (r.headD "", below ++ r)).map linkO)) := by
      rw [evF_comp, evF_comp, evF_pair, hf, entries, Option.bind_some, Option.bind_some, Option.bind_some,
        evF_prim, prim_distl, List.map_map, Option.bind_some, List.map_map]
      refine each_ev (enc := fun r => .q [atoms below, row r])
        (out := fun r => linkO (r.headD "", below ++ r)) fun r hr => ?_
      obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil (store.wide p hin values r (List.mem_filter.mp hr).1)
      rw [evF_pair, evF_comp, evF_comp, evF_prim, prim_id, Option.bind_some, evF_prim, atoms, row, prim_concat2,
        ← List.map_append]
      rfl
    simp only [evF_listF, List.mapM_cons, List.mapM_nil, evF_pair, evF_const, links]
    rfl
  have none_ : evF (.comp (.prim "null") (.sel 3)) Z = some (tv rs.isEmpty) := by
    rw [evF_comp, show evF (.sel 3) Z = some (.q (rs.map row)) from rfl, Option.bind_some, evF_prim, prim_null,
      List.isEmpty_map]
  refine .when hd rfl (kind_ "collection") (fun hk => ?_) fun hc => .when hd rfl none_ (fun hn => ?_) fun hn =>
    .when hd rfl (kind_ "prefix") (fun hk => ?_) fun hx => .when hd rfl (kind_ "item") (fun hk => ?_) fun hi => ?_
  · rw [Page.shown, if_pos (.inl (of_decide_eq_true hk)), Page.base, if_pos (of_decide_eq_true hk)]
    exact children (f := listF [.comp (.sel 5) (.sel 2)]) rfl rfl
  · rw [Page.shown, if_neg (fun h => h.elim (of_decide_eq_false hc) fun h => h.2 (List.isEmpty_iff.mp hn)),
      if_pos (List.isEmpty_iff.mp hn)]
    exact .pure hd rfl (missing_ev hd rfl)
  · rw [Page.shown, if_pos (.inr ⟨of_decide_eq_true hk, by simpa using hn⟩), Page.base,
      if_neg (of_decide_eq_false hc)]
    exact children (f := .sel 1) rfl rfl
  · -- an entity
    have hk := of_decide_eq_true hk
    have hne : rs ≠ [] := by simpa using hn
    have hrows : ∀ r ∈ rs, ∃ a b c d, r = [a, b, c, d] := by
      intro r hr
      have := store.lines p hin hk values r hr
      match r, this with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    obtain ⟨e, rfl⟩ : ∃ e, values = [e] := by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hin
      have := item_one hr hk
      exact List.length_eq_one_iff.mp (hat.2.symm.trans this)
    rw [Page.shown, if_neg (show ¬(p.kind = "collection" ∨ p.kind = "prefix" ∧ rs ≠ []) from fun h =>
      h.elim (of_decide_eq_false hc) fun h => of_decide_eq_false hx h.1), if_neg hne, if_pos hk]
    have tag : ∀ s, ∀ r ∈ rs, evF (.comp (.prim "eq") (.pair (.sel 2) (.const (.a s)))) (row r) =
        some (tv ((cellOf r).tag == s)) := by
      intro s r hr
      obtain ⟨a, b, c, d, rfl⟩ := hrows r hr
      exact (ev_equal (u := .a b) rfl rfl).trans (by rw [beq_atoms]; rfl)
    refine .when hd rfl (b := !(rs.map cellOf).any (·.tag == "0")) (by
      show evF (.comp (.prim "null") (.comp (.filter (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "0"))))) (.sel 3)))
        Z = _
      rw [evF_comp, evF_comp, show evF (.sel 3) Z = some (.q (rs.map row)) from rfl, Option.bind_some,
        filter_ev (b := fun r => (cellOf r).tag == "0") (tag "0"), Option.bind_some, evF_prim, prim_null,
        List.isEmpty_map, filter_isEmpty, List.any_map]
      rfl) (fun ha => ?_) fun ha => ?_
    · have ha : ¬((rows p [e]).map cellOf).any (·.tag == "0") = true := by
        intro h
        rw [show (rs.map cellOf).any (·.tag == "0") = true from h] at ha
        cases ha
      simp only [if_neg ha]
      exact .pure hd rfl (missing_ev hd rfl)
    have ha : ((rows p [e]).map cellOf).any (·.tag == "0") = true := by
      cases h : (rs.map cellOf).any (·.tag == "0") with
      | true => rfl
      | false => rw [h] at ha; cases ha
    simp only [if_pos ha]
    refine .cons hd (.pure (v := .q [.a "status", .a "200"]) hd rfl rfl) (.cons hd (.pure
      (v := .q [.a "kind", .a p.kind]) hd rfl rfl) (.cons hd (.pure (v := .q [.a "path", atoms [name, e]]) hd rfl rfl)
        (.cons hd (.pair hd (.const hd) (.pure hd rfl ?_)) (.cons hd (.pure (v := .q [.a "columns", atoms p.columns])
          hd rfl rfl) (.cons hd (.pair hd (.const hd) (.pure hd rfl ?_)) (.cons hd (.pair hd (.const hd) (.comp hd
            (.pure (v := .q [db, .a who, .q [.a e, .a name]]) hd rfl rfl) (offers name e rfl))) (.nil hd)))))))
    · rw [List.filter_map, List.map_map, List.map_map]
      refine kept_ev (enc := row) (xs := rs) (f := .sel 3) rfl (b := fun r => (cellOf r).tag == "3") (tag "3")
        (out := fun r => linkO ((cellOf r).one, [(cellOf r).one, (cellOf r).two])) fun r hr => ?_
      obtain ⟨a, b, c, d, rfl⟩ := hrows r (List.mem_filter.mp hr).1
      rfl
    · refine Eq.trans (kept_ev (enc := row) (xs := rs) (f := .sel 3) rfl
        (b := fun r => !((cellOf r).tag == "0") && !((cellOf r).tag == "3")) (fun r hr =>
          (ev_cond (tag "0" r hr) (fun h => by rw [h]; rfl) fun h => by
            rw [h]; exact ev_not (tag "3" r hr)))
        (out := fun r => factO ((cellOf r).own, [if (cellOf r).tag = "1" then [(cellOf r).one] else
          [(cellOf r).one, (cellOf r).two]])) fun r hr => ?_) (congrArg (fun l => some (Obj.q l)) (by
            simp only [List.filter_map, List.map_map]; rfl))
      have hr := (List.mem_filter.mp hr).1
      have t1 := tag "1" r hr
      obtain ⟨a, b, c, d, rfl⟩ := hrows r hr
      have pick : evF (.cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "1")))) (listF [.sel 3])
          (.pair (.sel 3) (.sel 4))) (row [a, b, c, d]) = some (row (if b = "1" then [c] else [c, d])) :=
        ev_cond t1 (fun h => by rw [ite_eq_left (beq_iff_eq.mp h : b = "1")]; rfl) fun h => by
          rw [ite_eq_right (beq_eq_false_iff_ne.mp h : ¬b = "1")]; rfl
      show evF (.pair (.sel 1) (listF [.cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "1")))) (listF [.sel 3])
        (.pair (.sel 3) (.sel 4))])) (row [a, b, c, d]) = _
      simp only [evF_pair, evF_listF, List.mapM_cons, List.mapM_nil, pick]
      rfl
  · rw [Page.shown, if_neg (fun h => h.elim (of_decide_eq_false hc) fun h => of_decide_eq_false hx h.1),
      if_neg (by simpa using hn), if_neg (of_decide_eq_false hi)]
    exact .pure hd rfl rfl

/-! ## What the reader makes fits what a caller is shown -/

omit hd in
/-- Each link leads somewhere, and only the root has no address. -/
theorem opened_addressed {m : Bootstrap.Mapping} {fts : NavPolicy.Types}
    {rows : Page → List String → List (List String)}
    {menu : Obj} (path : List String) :
    (∀ l ∈ (opened m fts rows menu path).links, l.2 ≠ []) ∧
      ((opened m fts rows menu path).kind ≠ "root" → (opened m fts rows menu path).path ≠ []) := by
  match path with
  | [] =>
    refine ⟨fun l hl => ?_, fun h => absurd rfl h⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact List.cons_ne_nil _ _
  | name :: values =>
    unfold opened
    dsimp only
    split
    · exact ⟨nofun, fun _ => List.cons_ne_nil _ _⟩
    · unfold Page.shown
      dsimp only
      split
      · refine ⟨fun l hl => ?_, fun _ => List.cons_ne_nil _ _⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        unfold Page.base
        dsimp only
        split <;> exact List.cons_ne_nil _ _
      split
      · exact ⟨nofun, fun _ => List.cons_ne_nil _ _⟩
      split
      · split
        · refine ⟨fun l hl => ?_, fun _ => List.cons_ne_nil _ _⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
          exact List.cons_ne_nil _ _
        · exact ⟨nofun, fun _ => List.cons_ne_nil _ _⟩
      · exact ⟨nofun, fun _ => List.cons_ne_nil _ _⟩

end
end Core.Serve.Commands
