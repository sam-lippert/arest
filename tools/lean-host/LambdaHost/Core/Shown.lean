import LambdaHost.Core.Paged
import LambdaHost.Core.SayAnswers
/-
WHAT resource ANSWERS. The verb by which a person's screen and an agent read a store answers what stands at the address
(opened), cut down to what the store grants the caller (answer), each fact spoken in its readings, and where the entity
has a status that a machine governs, that status (resource_run). It is one read: what is shown, what is said of it and
what is offered are all of the same representation after the cut, so nothing said of it tells what was withheld. The
page of an entity tells its fields too, beside all of that (fielded_run).
-/
namespace Core.Serve.Commands
open Mu Algebra Publication Reach Resource

/-- A representation with what else is told of it. -/
def Rep.with (r : Rep) (more : List (String × Obj)) : Obj := .q (r.fields ++ more.map fun p => .q [.a p.1, p.2])

/-- The status an entity is told to have: the first the store holds for it, and none where it holds none. -/
def statusOf (role : String → Nat → List String → List (List String)) (cur e : String) : String :=
  ((ddS (Subject.rowsAt role e (cur, 1))).map fun f => f.2.getD 1 "").headD ""

/-- The pages whose entities a machine governs. -/
def governed (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (ms : List Machine) : List String :=
  (ms.filterMap fun x => (topsOf m fts).lookup x.ty).eraseDups

/-- The status told with a representation. -/
def Rep.state (r : Rep) (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (ms : List Machine)
    (role : String → Nat → List String → List (List String)) (cur : String) : String :=
  if (governed m fts ms).isEmpty || (fts.lookup cur).isNone then ""
  else if r.kind = "item" ∧ r.path.headD "" ∈ governed m fts ms then statusOf role cur (r.path.getD 1 "") else ""

/-- What the compile checks of an app, so that a page is found by its address: few enough pages and names, and a
statement for the status. -/
def viewsReady (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (cur : String) (one : List Obj) : Bool :=
  decide ((Resource.routes (m.pages fts)).length < 2 ^ 62 ∧ ((m.turned fts).filter (·.holder.isSome)).length < 2 ^ 62 ∧
    (levels (m.pages fts)).length < 2 ^ 62) &&
  decide (let spaced := (topsOf m fts).filterMap fun (noun, top) =>
      if noun.replace " " "" == top then some (top, noun) else none
    let nouns := Std.HashMap.ofList spaced
    let across := (m.turned fts).flatMap fun c => (c.own :: c.holder.toList.flatMap fun h => h :: nouns[h]?.toList).map
        (c.name, ·)
    (spaced ++ across).length < 2 ^ 62) &&
  ((fts.lookup cur).isNone || (statement one (Subject.roleO (cur, 1))).isSome)

/-- viewsReady, the pages and the lists turned round listed once. -/
def viewsReadyFast (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (cur : String) (one : List Obj) : Bool :=
  let turned := m.turned fts
  let pages := m.tables ++ turned.map fun c => (c.name, c.columns, c.columns)
  decide ((Resource.routes pages).length < 2 ^ 62 ∧ (turned.filter (·.holder.isSome)).length < 2 ^ 62 ∧
    (levels pages).length < 2 ^ 62) &&
  decide (let spaced := (topsOf m fts).filterMap fun (noun, top) =>
      if noun.replace " " "" == top then some (top, noun) else none
    let nouns := Std.HashMap.ofList spaced
    let across := turned.flatMap fun c => (c.own :: c.holder.toList.flatMap fun h => h :: nouns[h]?.toList).map
        (c.name, ·)
    (spaced ++ across).length < 2 ^ 62) &&
  ((fts.lookup cur).isNone || (statement one (Subject.roleO (cur, 1))).isSome)

@[csimp] theorem viewsReady_eq_viewsReadyFast : @viewsReady = @viewsReadyFast := rfl

theorem views_fit {m : Bootstrap.Mapping} {fts : NavPolicy.Types} {cur : String} {one : List Obj}
    (h : viewsReady m fts cur one = true) : (pages m fts).length < 2 ^ 62 ∧
      Fits (m.pages fts) (m.turned fts) (topsOf m fts) ∧
        ((fts.lookup cur).isSome → (statement one (Subject.roleO (cur, 1))).isSome) := by
  simp only [viewsReady, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  refine ⟨by rwa [pages, List.length_map], ⟨h4, h2, h3⟩, fun hs => ?_⟩
  cases hc : fts.lookup cur with
  | none => rw [hc] at hs; cases hs
  | some _ => simpa [hc] using h5

/-- Each fact shown has a row to be spoken. -/
theorem opened_rows {m : Bootstrap.Mapping} {fts : NavPolicy.Types} {rows : Page → List String → List (List String)}
    {menu : Obj} (path : List String) : ∀ f ∈ (opened m fts rows menu path).facts, f.2 ≠ [] := by
  match path with
  | [] => exact nofun
  | name :: values =>
    unfold opened
    dsimp only
    split
    · exact nofun
    · unfold Page.shown
      dsimp only
      split
      · exact nofun
      rename_i h1
      split
      · exact nofun
      rename_i h2
      split
      · split
        · intro f hf
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
          exact List.cons_ne_nil _ _
        · exact nofun
      · intro f hf
        rw [List.mem_singleton.mp hf]
        exact h2

/-- An entity's page is the one its address names: its collection and its name. -/
theorem opened_item {m : Bootstrap.Mapping} {fts : NavPolicy.Types} {rows : Page → List String → List (List String)}
    {menu : Obj} {path : List String} (hk : (opened m fts rows menu path).kind = "item") :
    (opened m fts rows menu path).path = path ∧ ∃ t e, path = [t, e] := by
  match path with
  | [] => exact absurd (show "root" = "item" from hk) (by decide)
  | name :: values =>
    unfold opened at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · exact absurd (show "error" = "item" from hk) (by decide)
    · rename_i p hp
      have hin := List.mem_of_find?_eq_some hp
      have hat : (p.name == name && p.arity == values.length) = true := by
        have := List.find?_some hp
        exact this
      simp only [Bool.and_eq_true, beq_iff_eq] at hat
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hin
      have one : r.kind = "item" → ∃ t e, name :: values = [t, e] := fun hi => by
        obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (hat.2.symm.trans (item_one hr hi))
        exact ⟨name, e, by rw [he]⟩
      unfold Page.shown at hk ⊢
      dsimp only at hk ⊢
      split at hk
      · rename_i h1
        rw [if_pos h1]
        exact ⟨rfl, one hk⟩
      rename_i h1
      rw [if_neg h1]
      split at hk
      · exact absurd (show "error" = "item" from hk) (by decide)
      rename_i h2
      rw [if_neg h2]
      split at hk
      · rename_i h3
        rw [if_pos h3]
        split at hk
        · rename_i h4
          rw [if_pos h4]
          exact ⟨rfl, one hk⟩
        · exact absurd (show "error" = "item" from hk) (by decide)
      · rename_i h3
        exact absurd hk h3

theorem answer_item {stored tabs : Bootstrap.Tables} {turned : List Bootstrap.Turned} {tops : List (String × String)}
    {writable : Bool} {s : Scope} {path : List String} {r : Rep}
    (hk : (answer stored tabs turned tops writable s path r).kind = "item") :
    r.kind = "item" ∧ (answer stored tabs turned tops writable s path r).path = r.path := by
  unfold answer at hk ⊢
  split at hk
  · rename_i h
    rw [if_pos h]
    exact ⟨hk, rfl⟩
  rename_i h
  rw [if_neg h]
  split at hk
  · rename_i h'
    rw [if_pos h']
    exact ⟨hk, rfl⟩
  · exact absurd (show "error" = "item" from hk) (by decide)

theorem answer_rows {stored tabs : Bootstrap.Tables} {turned : List Bootstrap.Turned} {tops : List (String × String)}
    {writable : Bool} {s : Scope} {path : List String} {r : Rep} (h : ∀ f ∈ r.facts, f.2 ≠ []) :
    ∀ f ∈ (answer stored tabs turned tops writable s path r).facts, f.2 ≠ [] := by
  intro f hf
  unfold answer at hf
  split at hf
  · exact h f hf
  split at hf
  · simp only [Rep.shown] at hf
    split at hf
    · exact h f (List.mem_filter.mp hf).1
    · exact h f hf
  · cases hf

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)

theorem _root_.Core.Reach.Ans.cat (hq : DedupDefs defs) (xs ys : List Obj) :
    Ans defs reg (.prim "cat") (.q [.q xs, .q ys]) (.q (xs ++ ys)) := by
  have := Den_cat_v hq (reg := reg) (xs.map Obj.toV) (ys.map Obj.toV)
  rw [← List.map_append] at this
  show Den defs reg (.s "cat") _ = _
  simpa [Obj.toV, toVL_eq] using this

include hd

/-- A representation is spoken fact by fact. -/
theorem spoken_run (hq : DedupDefs defs) {say : String} {spoke : String → List String → Obj}
    (says : ∀ k vs, Ans defs reg (.prim say) (.q [.q [], .q [], .q [.a k, row vs]]) (spoke k vs)) {r : Rep}
    (full : ∀ f ∈ r.facts, f.2 ≠ []) :
    Ans defs reg (speakWith say true) r.obj
      (r.with [("readings", .q (r.facts.map fun f => spoke f.1 (f.2.headD [])))]) := by
  refine .comp hd (.pair hd (.pure (v := r.obj) hd rfl (prim_id _)) (.cons hd (.pair hd (.const hd) (.comp hd
    (.pure (v := .q (r.facts.map factO)) hd rfl rfl) (.each hd (enc := factO) (out := fun f => spoke f.1 (f.2.headD []))
      fun f hf => ?_))) (.nil hd))) (.cat hq r.fields _)
  obtain ⟨k, rows⟩ := f
  obtain ⟨vs, more, hr⟩ := List.exists_cons_of_ne_nil (full _ hf)
  simp only at hr
  subst hr
  exact .comp hd (.cons hd (.const hd) (.cons hd (.const hd) (.cons hd (.pure (v := .q [.a k, row vs]) hd rfl rfl)
    (.nil hd)))) (says k vs)

/-- **What resource answers.** -/
theorem resource_run (hq : DedupDefs defs) {one many whole : List Obj} {quote : String → String} {db : Obj}
    {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
    {all : String → List (List String)} (h : Answered defs reg one many whole quote db w O role all)
    {m : Bootstrap.Mapping} {fts : NavPolicy.Types} {ms : List Machine} {cur : String}
    {rules captions : List (String × String)}
    (ready : viewsReady m fts cur one = true) {who : String}
    {rows : Page → List String → List (List String)} (store : Pages defs reg m fts db rows) {menu : Obj}
    {path : List String} {more : List Obj}
    (offers : ∀ t e, path = [t, e] → Ans defs reg (.prim "verb:actions") (.q [db, .a who, .q [.a e, .a t]]) menu)
    {s : Scope}
    (scope : Ans defs reg (.prim "app:access") (.q [db, .a who, .q [.a "resource", .a (path.headD "")]]) s.obj)
    {say : String} {spoke : String → List String → Obj}
    (says : ∀ k vs, Ans defs reg (.prim say) (.q [.q [], .q [], .q [.a k, row vs]]) (spoke k vs))
    (small : ∀ e, (Subject.rowsAt role e (cur, 1)).length < 2 ^ 62)
    (binary : ∀ e, ∀ f ∈ Subject.rowsAt role e (cur, 1), 1 < f.2.length) {edits refs notes items : Obj} {hidden : List String} :
    let v := answer m.tables (m.pages fts) (m.turned fts) (topsOf m fts) true s path (opened m fts rows menu path)
    let readings := ("readings", Obj.q (v.facts.map fun f => spoke f.1 (f.2.headD [])))
    let W := Obj.q [db, s.obj, v.with [readings], .a who]
    (v.kind ≠ "error" → Ans defs reg (.prim "app:menu") W edits ∧
      Ans defs reg (referred m fts (topsOf m fts) captions) W refs ∧
      Ans defs reg (ruleNotes rules) W notes ∧ Ans defs reg (ListItem.itemsF m fts hidden captions cur (governed m fts ms)) W items) →
    Ans defs reg (resourceWith say m fts ms true true cur rules captions hidden) (.q [db, .a who, .q (atoms path :: more)])
      (if v.kind = "error" then v.with [readings] else v.with [readings, ("state", .a (v.state m fts ms role cur)),
        ("commands", edits), ("references", refs), ("explanations", notes), ("items", items)]) := by
  intro v readings W rest
  obtain ⟨few, fit, asked⟩ := views_fit ready
  have full : ∀ f ∈ v.facts, f.2 ≠ [] := answer_rows (opened_rows path)
  have read := read_run hd few store (more := more) offers
  have shown := restrict_run (stored := m.tables) (writable := true) hd fit scope read (opened_addressed path).1
    fun h _ => (opened_addressed path).2 h
  let X := Obj.q [db, .a who, .q (atoms path :: more)]
  have base : Ans defs reg (authorized m fts (topsOf m fts) (speakWith say true) true true) X W := by
    refine .comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd shown (.cons hd
      (.pure (v := .a who) hd rfl rfl) (.nil hd)))) ?_
    exact .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.comp hd
      (.pure (v := .q [s.obj, v.obj]) hd rfl rfl) (.comp hd (.pure (v := v.obj) hd rfl rfl)
        (spoken_run hd hq says full))) (.cons hd (.pure hd rfl rfl) (.nil hd))))
  refine .comp hd base (.when hd rfl (b := decide (v.kind = "error")) ((ev_equal (u := .a v.kind) rfl rfl).trans
    (by rw [beq_atoms]; rfl)) (fun he => ?_) fun he => ?_)
  · rw [if_pos (of_decide_eq_true he)]
    exact .pure hd rfl rfl
  rw [if_neg (of_decide_eq_false he)]
  obtain ⟨hm, hr, hn, hi⟩ := rest (of_decide_eq_false he)
  let Y := Obj.q [db, v.with [readings]]
  have path_ : evF (.comp (.sel 2) (.comp (.sel 3) (.sel 2))) Y = some (atoms v.path) := rfl
  have pages_ : v.kind = "item" → ∃ t e, v.path = [t, e] := fun hk => by
    obtain ⟨hk, hp⟩ := answer_item hk
    obtain ⟨hq, he⟩ := opened_item hk
    rw [show v.path = _ from hp, hq]
    exact he
  have state : Ans defs reg (if (governed m fts ms).isEmpty || (fts.lookup cur).isNone then .const (.a "") else
      .cond (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 2) (.sel 2))) (.const (.a "item"))))
        (.cond (.comp (.prim "member") (.pair (.comp (.sel 1) (.comp (.sel 2) (.comp (.sel 3) (.sel 2))))
          (.const (.q ((governed m fts ms).map .a)))))
          (.comp (.cond (.prim "null") (.const (.a "")) (.sel 1)) (.comp (.alpha (.sel 3)) (.comp (subjectRowsF [cur])
            (.pair (.sel 1) (.comp (.sel 2) (.comp (.sel 2) (.comp (.sel 3) (.sel 2)))))))) (.const (.a "")))
        (.const (.a ""))) Y (.a (v.state m fts ms role cur)) := by
    unfold Rep.state
    split
    · exact .const hd
    rename_i hg
    simp only [Bool.or_eq_true, not_or] at hg
    refine .when hd rfl (b := decide (v.kind = "item")) ((ev_equal (u := .a v.kind) rfl rfl).trans
      (by rw [beq_atoms]; rfl)) (fun hk => ?_) fun hk => ?_
    · have hk := of_decide_eq_true hk
      obtain ⟨t, e, hp⟩ := pages_ hk
      refine .when hd rfl (b := (governed m fts ms).contains t) (ev_among (s := t) (ss := governed m fts ms) (by
        rw [evF_comp, path_, hp]; rfl) rfl) (fun hc => ?_) fun hc => ?_
      · rw [if_pos ⟨hk, by rw [hp]; exact List.contains_iff_mem.mp hc⟩]
        have hs : (fts.lookup cur).isSome := by
          cases hl : fts.lookup cur with
          | none => rw [hl] at hg; exact absurd rfl hg.2
          | some _ => rfl
        have found := Subject.readRolesF_all hd (dedupSpec hq) h e [(cur, 1)] (by
          intro r hr
          rw [List.mem_singleton.mp hr]
          exact ⟨Nat.one_pos, asked hs⟩) (by
          simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using small e)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil] at found
        refine .comp hd (.comp hd (.comp hd (.pure (v := .q [db, .a e]) hd rfl (by
          rw [evF_pair, evF_comp, path_, hp]; rfl)) (.comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.cons hd
            (.pure (v := Subject.probeO e (cur, 1)) hd rfl rfl) (.nil hd))) found)) (.pure hd rfl (each_ev
              (enc := Fact.obj) (out := fun f => .a (f.2.getD 1 "")) fun f hf => ?_))) ?_
        · obtain ⟨k, vs⟩ := f
          have := binary e _ (mem_ddS.mp hf)
          match vs, this with
          | a :: b :: c, _ => rfl
        · unfold statusOf
          rw [hp]
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          refine .when hd rfl (b := (ddS (Subject.rowsAt role e (cur, 1))).isEmpty) (by
            rw [evF_prim, prim_null, List.isEmpty_map]) (fun hz => ?_) fun hz => ?_
          · rw [List.isEmpty_iff.mp hz]
            exact .const hd
          · obtain ⟨f, fs, hf⟩ := List.exists_cons_of_ne_nil (by simpa using hz :
              ddS (Subject.rowsAt role e (cur, 1)) ≠ [])
            refine .pure hd rfl ?_
            simp only [hf]
            rfl
      · rw [if_neg fun ho => by rw [hp] at ho; exact absurd (List.contains_iff_mem.mpr ho.2) (by simpa using hc)]
        exact .const hd
    · rw [if_neg fun ho => of_decide_eq_false hk ho.1]
      exact .const hd
  have tail_ : Ans defs reg (listF [.pair (.const (.a "state")) (.comp _ (.pair (.sel 1) (.sel 3))),
      .pair (.const (.a "commands")) (.prim "app:menu"),
      .pair (.const (.a "references")) (referred m fts (topsOf m fts) captions),
      .pair (.const (.a "explanations")) (ruleNotes rules), .pair (.const (.a "items")) (ListItem.itemsF m fts hidden captions cur (governed m fts ms))]) W (.q [.q [.a "state", .a (v.state m fts ms role cur)],
        .q [.a "commands", edits], .q [.a "references", refs], .q [.a "explanations", notes], .q [.a "items", items]]) :=
    .cons hd (.pair hd (.const hd) (.comp hd (.pure (v := Y) hd rfl rfl) state)) (.cons hd (.pair hd (.const hd) hm)
      (.cons hd (.pair hd (.const hd) hr) (.cons hd (.pair hd (.const hd) hn)
        (.cons hd (.pair hd (.const hd) hi) (.nil hd)))))
  refine .comp hd (.pair hd (.pure (v := v.with [readings]) hd rfl rfl) tail_) ?_
  have := Ans.cat (reg := reg) hq (v.fields ++ [.q [.a "readings", readings.2]]) [.q [.a "state",
    .a (v.state m fts ms role cur)], .q [.a "commands", edits], .q [.a "references", refs],
        .q [.a "explanations", notes], .q [.a "items", items]]
  rw [List.append_assoc] at this
  exact this

end

section
variable {defs : Defs} {reg : Reg}

/-- **The page of an entity tells its fields after all else that it tells, and any other page stays as it is.** -/
theorem fielded_run (hd : CoreDefs defs) {m : Bootstrap.Mapping} {fts : List (String × List Verbalization.Words)}
    {readings : List (String × String)} {design : List Fact} {read : Form} {x first fields : Obj} {kind : String} {rest : List Obj}
    (h : Ans defs reg read x (.q (first :: .q [.a "kind", .a kind] :: rest)))
    (told : kind = "item" → Ans defs reg (EntityFields.fieldsF m fts readings design) (.q (first :: .q [.a "kind", .a kind] :: rest)) fields) :
    Ans defs reg (EntityFields.fielded m fts readings design read) x
      (.q (first :: .q [.a "kind", .a kind] :: (rest ++ if kind = "item" then [.q [.a "fields", fields]] else []))) := by
  refine .comp hd h (.when (b := kind == "item") hd rfl ?_ (fun yes => ?_) fun no => ?_)
  · rfl
  · have item := eq_of_beq yes
    rw [ite_eq_left item]
    exact .op hd rfl (.pair hd (.pure hd rfl rfl) (.cons hd (.pair hd (.const hd) (told item)) (.nil hd))) rfl
  · rw [ite_eq_right (by simpa using no), List.append_nil]
    exact .pure hd rfl rfl

end

/-- What is proved of a page: what stands at its address, what of that the caller is shown and what a page keeps
back. -/
structure Opening (reg : Reg) : Prop where
  read : ∀ defs, type_of% (@read_run defs reg)
  shown : Viewing reg
  answers : ∀ defs, type_of% (@resource_run defs reg)
  fields : ∀ defs, type_of% (@fielded_run defs reg)

theorem opening (reg : Reg) : Opening reg :=
  ⟨fun defs => @read_run defs reg, viewing reg, fun defs => @resource_run defs reg, fun defs => @fielded_run defs reg⟩

end Core.Serve.Commands
