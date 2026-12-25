import LambdaHost.Core.ReachRun
import LambdaHost.Core.Publication

/-! # The reads as they are asked

The loop reads through definitions the core also emits (app:roleSets, app:roles, app:load). A role's statement is a
definition named for the role, and a whole fact type's is found in an index. What SQLite answers for those statements is
all that is taken as given here. -/
namespace Core.Reach
open Mu Algebra Publication Serve

/-- A name stands for a form where the table gives it what the form means. Its definition need not be the form: the
census writes a form that recurs once, by a name of its own (Core.Share), and what it prints gives each name the meaning
of the form it was given for it (serve_means). -/
def Stands (defs : Defs) (reg : Reg) (k : String) (f : Form) : Prop :=
  Den defs reg (.s k) = Den defs reg f.toV

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

theorem Ans.cond {p f g : Form} {x v : Obj} {b : Bool} (hp : Ans defs reg p x (tv b))
    (hf : b = true → Ans defs reg f x v) (hg : b = false → Ans defs reg g x v) : Ans defs reg (.cond p f g) x v := by
  simp only [Ans, Form.toV] at *
  rw [show V.q #[V.s "COND", p.toV, f.toV, g.toV] = form "COND" [p.toV, f.toV, g.toV] from rfl,
    Den_cond defs reg hd.base.cond, hp, toV_tv]
  cases b
  · exact hg rfl
  · exact hf rfl

omit hd in
theorem Ans.named {k : String} {f : Form} {x v : Obj} (hk : primV k = .s k) (h : Stands defs reg k f)
    (hf : Ans defs reg f x v) : Ans defs reg (.prim k) x v := by
  simp only [Ans, Form.toV] at *
  rw [hk, h]
  exact hf

theorem Ans.const {o x : Obj} : Ans defs reg (.const o) x o := .pure hd rfl rfl

/-- A form over a sequence of one. -/
theorem Ans.one {f : Form} {x v : Obj} (h : Ans defs reg f x v) : Ans defs reg (.alpha f) (.q [x]) (.q [v]) :=
  .each (α := Unit) hd (xs := [()]) (enc := fun _ => x) (out := fun _ => v) fun _ _ => h

/-- A test a form answers purely decides as it does. -/
theorem Ans.when {p f g : Form} {x v : Obj} {b : Bool} (hu : p.usesDedup = false) (hp : evF p x = some (tv b))
    (hf : b = true → Ans defs reg f x v) (hg : b = false → Ans defs reg g x v) : Ans defs reg (.cond p f g) x v :=
  .cond hd (.pure hd hu hp) hf hg
end

/-! ## A statement found by its key -/

/-- The statement of the first row with this key. -/
def statement (rows : List Obj) (key : Obj) : Option String :=
  (rows.find? fun r => Obj.beq (Keyed.headO r) key).bind fun
    | .q (_ :: .a sql :: _) => some sql
    | _ => none

/-- Rows that an index can be made of, each with a statement. -/
def Phrased (rows : List Obj) : Prop := rows.length < 2 ^ 62 ∧ ∀ r ∈ rows, ∃ k sql rest, r = .q (k :: .a sql :: rest)

/-- The index finds it: the emitted lookup starts with that row. -/
theorem statement_found {rows : List Obj} (fit : Phrased rows) {key : Obj} {sql : String}
    (h : statement rows key = some sql) :
    (∃ k rest more, atKeyP (.q [key, Sql.keyed rows]) = some (.q (.q (k :: .a sql :: rest) :: more))) ∧
      hasKeyP (.q [key, Sql.keyed rows]) = some (tv true) := by
  obtain ⟨ix, hix, look⟩ := Keyed.keyed_find rows
    (fun r hr => by obtain ⟨k, sql, rest, rfl⟩ := fit.2 r hr; exact ⟨_, _, rfl⟩) fit.1
  rw [Sql.keyed, hix, Option.getD_some, (look key).1, (look key).2]
  simp only [statement, Option.bind_eq_some_iff] at h
  obtain ⟨r, found, h⟩ := h
  have hr := List.mem_of_find?_eq_some found
  have hk := List.find?_some found
  refine ⟨?_, by rw [List.any_eq_true.mpr ⟨r, hr, hk⟩]⟩
  rw [← List.head?_filter] at found
  obtain ⟨more, hm⟩ : ∃ more, (rows.filter fun r => Obj.beq (Keyed.headO r) key) = r :: more := by
    cases hf : rows.filter fun r => Obj.beq (Keyed.headO r) key with
    | nil => simp [hf] at found
    | cons a l => exact ⟨l, by simp [hf] at found; rw [found]⟩
  obtain ⟨k, sql', rest, rfl⟩ := fit.2 r hr
  obtain rfl : sql' = sql := by simpa using h
  exact ⟨k, rest, more, by rw [hm]⟩

theorem stated_statement {rows : List Obj} (fit : Phrased rows) {key : Obj}
    (h : (stated rows).contains (DS.vt key) = true) : (statement rows key).isSome := by
  simp only [stated, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at h
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨k, sql, rest, rfl⟩ := fit.2 r hr
  have hk : k = key := DS.vt_inj (by simpa using h)
  cases hf : rows.find? fun r => Obj.beq (Keyed.headO r) key with
  | none =>
    have := List.find?_eq_none.mp hf _ hr
    exact absurd ((DS.beq_iff _ _).mpr hk) this
  | some r' =>
    obtain ⟨k', sql', rest', rfl⟩ := fit.2 r' (List.mem_of_find?_eq_some hf)
    simp [statement, hf]

theorem phrased_fits {rows : List Obj} (h : phrased rows = true) : Phrased rows := by
  simp only [phrased, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := h.2 r hr
  split at this
  · exact ⟨_, _, _, rfl⟩
  · cases this

/-! ## What the store is asked -/

/-- Values as one text: each as quote writes it, between brackets. -/
def listText (quote : String → String) (xs : List String) : String :=
  "".intercalate ["[", ",".intercalate (xs.map quote), "]"]

/-- A fact's value at a position, and no value where there is none. -/
def valueAt? (f : Fact) (pos : Option Nat) : String := (pos.bind (f.2[·]?)).getD ""

/-- The store's answers: the facts of a type with one of these values at a role, and all of a type. -/
structure Store where
  role : String → Nat → List String → List Fact
  whole : String → List Fact

/-- What is given of the store. The definitions the loop reads by are those the core writes over its indexes of
statements. SQLite answers the statement for a role and one value, and the statement for a role and several, with the
rows that have one of them there, and a fact type's own statement with all its rows; O is what the store holds. -/
structure Answered (defs : Defs) (reg : Reg) (one many whole : List Obj) (quote : String → String) (db : Obj)
    (w : String → Option Nat) (O : Fact → Prop) (role : String → Nat → List String → List (List String))
    (all : String → List (List String)) : Prop where
  roles : Stands defs reg "app:roles" (Serve.readRolesF Sql.oneAt)
  rows : Stands defs reg "app:rows" (Serve.roleRowsF Sql.oneAt)
  roleSets : Stands defs reg "app:roleSets" readRoleSetsF
  oneSaid : ∀ k n sql, statement one (.q [.a k, .n n]) = some sql →
    Stands defs reg (Sql.roleName Sql.oneAt k n) (.const (.a sql))
  manySaid : ∀ k n sql, statement many (.q [.a k, .n n]) = some sql →
    Stands defs reg (Sql.roleName Sql.manyAt k n) (.const (.a sql))
  load : Stands defs reg "app:load" (Sql.loadF (Sql.keyed whole))
  implode : defs["implode"]? = none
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

/-- Every fact asked for is answered, and only facts the store holds are. -/
structure Store.Answers (s : Store) (O : Fact → Prop) : Prop where
  role : ∀ k j xs f, O f → f.1 = k → valueAt? f (some j) ∈ xs → f ∈ s.role k j xs
  whole : ∀ k f, O f → f.1 = k → f ∈ s.whole k
  held : ∀ k j xs, ∀ f ∈ s.role k j xs, O f ∧ f.1 = k ∧ valueAt? f (some j) ∈ xs
  heldWhole : ∀ k, ∀ f ∈ s.whole k, O f ∧ f.1 = k

/-- What the store answers, as facts. -/
def rowsStore (role : String → Nat → List String → List (List String)) (all : String → List (List String)) : Store where
  role k j xs := if xs.isEmpty then [] else ddS ((role k j xs).map (k, ·))
  whole k := (all k).map (k, ·)

section
variable {defs : Defs} {reg : Reg} {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}

theorem Answered.answers (h : Answered defs reg one many whole quote db w O role all) :
    (rowsStore role all).Answers O where
  role := by
    rintro k j xs ⟨_, vs⟩ ho rfl hx
    have : xs.isEmpty = false := by cases xs <;> simp_all
    simp only [rowsStore, this, Bool.false_eq_true, ↓reduceIte, mem_ddS, List.mem_map]
    exact ⟨vs, (h.heldAt _ _ _ _).mpr ⟨ho, hx⟩, rfl⟩
  whole := by
    rintro k ⟨_, vs⟩ ho rfl
    exact List.mem_map.mpr ⟨vs, (h.held _ _).mpr ho, rfl⟩
  held := by
    intro k j xs f hf
    simp only [rowsStore] at hf
    split at hf
    · cases hf
    · obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp (mem_ddS.mp hf)
      exact ⟨((h.heldAt _ _ _ _).mp hv).1, rfl, ((h.heldAt _ _ _ _).mp hv).2⟩
  heldWhole := by
    intro k f hf
    obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp hf
    exact ⟨(h.held _ _).mp hv, rfl⟩

variable (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd

/-- Rows to the facts of their type. -/
theorem tagged {k : String} {rows : List (List String)} {g : Form} {x : Obj}
    (h : Ans defs reg g x (.q [.a k, .q (rows.map row)])) :
    Ans defs reg (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") g)) x (popObj (rows.map (k, ·))) := by
  refine .comp hd (.comp hd h (.pure hd rfl (by rw [evF_prim, prim_distl]))) (.pure hd rfl ?_)
  rw [List.map_map, popObj, List.map_map]
  exact each_ev fun vs _ => rfl

omit hd in
/-- One batch of facts, joined. -/
theorem joined (fs : List Fact) : evF (.prim "concat") (.q [popObj fs]) = some (popObj fs) := by
  rw [evF_prim, popObj, show [Obj.q (fs.map Fact.obj)] = [fs.map Fact.obj].map .q from rfl, prim_concat]
  simp

/-- **A statement asked for by its name.** The name is made of what is asked, and what has that name answers, so
nothing else that is defined has a part in it. -/
theorem statementF_run (himp : defs["implode"]? = none) {p sql : String} {parts : List Form} {x : Obj} {vs : List Obj}
    (atoms : ∀ v ∈ vs, isAtomV v.toV = true) (hp : Ans defs reg (listF parts) x (.q vs))
    (said : Stands defs reg ("".intercalate (p :: vs.map fun v => txt v.toV)) (.const (.a sql))) :
    Ans defs reg (Sql.statementF p parts) x (.a sql) := by
  have named : Ans defs reg (Sql.nameF p parts) x (.a ("".intercalate (p :: vs.map fun v => txt v.toV))) := by
    refine .comp hd (.pair hd (.const hd) (.cons hd (.const hd) hp)) ?_
    have := prim_implode "" (V.s p :: vs.map Obj.toV) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv; exact atoms o ho)
    simp only [Ans, Form.toV, show primV "implode" = .s "implode" from rfl]
    rw [Den_prim defs reg himp (by decide), show (Obj.q [.a "", .q (.a p :: vs)]).toV =
      .q #[.s "", .q (V.s p :: vs.map Obj.toV).toArray] by simp only [toV_q, List.map_cons, List.map_nil]; rfl,
      primOr, this]
    simp [Except.toOption, txt, Function.comp_def, Obj.toV]
  refine .comp hd (.pair hd named (.const hd)) ?_
  simp only [Ans, Form.toV, show primV "apply" = .s "apply" from rfl, toV_q, List.map_cons, List.map_nil]
  rw [show (Obj.a ("".intercalate (p :: vs.map fun v => txt v.toV))).toV =
    V.s ("".intercalate (p :: vs.map fun v => txt v.toV)) from rfl]
  refine (Den_apply defs reg hd.base.apply _ _).trans ?_
  rw [show Den defs reg (.s _) = _ from said]
  exact Ans.const (defs := defs) (reg := reg) (o := .a sql) (x := .q []) hd

/-- The statement a request for a role names. -/
theorem roleSql_run (himp : defs["implode"]? = none) {p k sql : String} {n : Nat} {y : Obj}
    (said : Stands defs reg (Sql.roleName p k n) (.const (.a sql))) :
    Ans defs reg (Sql.statementF p [.comp (.sel 1) (.comp (.sel 1) (.sel 2)), .const (.a " "),
      .comp (.sel 2) (.comp (.sel 1) (.sel 2))]) (.q [db, .q [.q [.a k, .n n], y]]) (.a sql) :=
  statementF_run hd himp (vs := [.a k, .a " ", .n n]) (by simp [isAtomV, Obj.toV]) (.pure hd rfl rfl) said

include hq

/-- The reader of roles asks the one statement named for the role, with the value bound. -/
theorem readRolesF_run (himp : defs["implode"]? = none) {p k x sql : String} {n : Nat} {rows : List (List String)}
    (said : Stands defs reg (Sql.roleName p k n) (.const (.a sql))) (few : rows.length < 2 ^ 62)
    (ask : Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q [.a x]]) (.q (rows.map row))) :
    Ans defs reg (Serve.readRolesF p) (.q [db, .q [.q [.q [.a k, .n n], .a x]]]) (popObj (ddS (rows.map (k, ·)))) := by
  let X := Obj.q [db, .q [.q [.a k, .n n], .a x]]
  have sel := roleSql_run (reg := reg) (db := db) (y := .a x) hd himp said
  have asked := Ans.comp hd (.cons hd (.pure (f := .sel 1) (x := X) hd rfl rfl) (.cons hd sel (.cons hd
    (.cons hd (.pure (f := .comp (.sel 2) (.sel 2)) hd rfl rfl) (.nil hd)) (.nil hd)))) ask
  have facts := tagged hd (.pair hd (.pure (f := .comp (.sel 1) (.comp (.sel 1) (.sel 2))) (v := .a k) hd rfl rfl) asked)
  have : popObj (ddS (rows.map (k, ·))) = .q (dedupL ((rows.map (k, ·)).map Fact.obj)) := by
    rw [dedupL_emb fun _ _ => obj_inj]; rfl
  rw [this]
  have one : Ans defs reg (.comp (.alpha _) (.prim "distl")) (.q [db, .q [.q [.q [.a k, .n n], .a x]]])
      (.q [popObj (rows.map (k, ·))]) := .comp hd (.pure (v := .q [X]) hd rfl rfl) (.one hd facts)
  exact .dedup hd hq (.comp hd one (.pure hd rfl (joined _))) (by simpa using few)

omit hq in
/-- The values bound as one text. -/
theorem listText_run (h : Answered defs reg one many whole quote db w O role all) {x : Obj} {xs : List String}
    (hx : evF (.sel 3) x = some (.q (xs.map .a))) :
    Ans defs reg (Sql.listTextF (.sel 3)) x (.a (listText quote xs)) := by
  have join : ∀ (sep : String) (ys : List String),
      Ans defs reg (.prim "implode") (.q [.a sep, .q (ys.map .a)]) (.a (sep.intercalate ys)) := by
    intro sep ys
    have := prim_implode sep (ys.map V.s) (by simp [isAtomV])
    simp only [Ans, Form.toV, show primV "implode" = .s "implode" from rfl]
    rw [Den_prim defs reg h.implode (by decide), show (Obj.q [.a sep, .q (ys.map .a)]).toV =
      .q #[.s sep, .q (ys.map V.s).toArray] by simp only [toV_q, List.map_cons, List.map_nil, List.map_map]; rfl,
      primOr, this]
    simp [Except.toOption, txt, Function.comp_def, Obj.toV]
  have quoted := Ans.comp hd (.pure hd rfl hx) (.each (f := .prim "quote_str") (enc := Obj.a) (out := .a ∘ quote) hd
    fun x _ => h.quoted x)
  rw [← List.map_map] at quoted
  exact .comp hd (.pair hd (.const hd) (.cons hd (.const hd) (.cons hd (.comp hd (.pair hd (.const hd) quoted)
    (join "," _)) (.cons hd (.const hd) (.nil hd))))) (join "" ["[", ",".intercalate (xs.map quote), "]"])

/-- The reader of a role's facts for several values. For one it asks as the reader of roles does, and for more by one
statement with all of them bound as one text. -/
theorem readRoleSetsF_run (h : Answered defs reg one many whole quote db w O role all)
    {k : String} {j : Nat}
    (h1 : (statement one (.q [.a k, .n (j + 1)])).isSome) (h2 : (statement many (.q [.a k, .n (j + 1)])).isSome)
    (xs : List String) :
    Ans defs reg readRoleSetsF (.q [db, .q [.q [.a k, .n (j + 1)]], .q (xs.map .a)])
      (popObj ((rowsStore role all).role k j xs)) := by
  obtain ⟨sql, h1⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨sqls, h2⟩ := Option.isSome_iff_exists.mp h2
  refine .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => ?_
  refine .when (b := xs.isEmpty) hd rfl (by simp [evF_comp, evF_sel, evF_prim, prim_null]) (fun he => ?_) fun he => ?_
  · simp only [rowsStore, he, ↓reduceIte]
    exact .const hd
  obtain ⟨x, xs, rfl⟩ : ∃ x ys, xs = x :: ys := by cases xs <;> simp_all
  simp only [rowsStore, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  have tail : evF (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
      (.q [db, .q [.q [.a k, .n (j + 1)]], .q ((x :: xs).map .a)]) = some (tv xs.isEmpty) := by
    rw [evF_comp, show evF (.comp (.prim "tl") (.sel 3)) (.q [db, .q [.q [.a k, .n (j + 1)]], .q ((x :: xs).map .a)]) =
      some (.q (xs.map .a)) from rfl, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  refine .when (b := xs.isEmpty) hd rfl tail (fun he => ?_) fun he => ?_
  · obtain rfl := List.isEmpty_iff.mp he
    exact .comp hd (.pure (v := .q [db, .q [.q [.q [.a k, .n (j + 1)], .a x]]]) hd rfl rfl)
      (.named rfl h.roles (readRolesF_run hd hq h.implode (h.oneSaid _ _ _ h1) (h.fewAt _ _ _) (h.byOne _ _ _ h1 x)))
  · refine .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.comp hd (.pair hd
      (.pure (v := .q [.q [.a k, .n (j + 1)]]) hd rfl rfl) (listText_run hd h rfl)) (.pure hd rfl rfl)))
      (readRolesF_run hd hq h.implode (h.manySaid _ _ _ h2) (h.fewAt _ _ _) (h.bySeveral _ _ _ h2 (x :: xs)))

omit hq in

end

end Core.Reach
