import LambdaHost.Core.ReachRun
import LambdaHost.Core.Publication

/-! # The reads as they are asked

The loop reads through definitions the core also emits (app:roleSets, app:roles, app:load), which name the statements
an index holds. What SQLite answers for those statements is all that is taken as given here. -/
namespace Core.Reach
open Mu Algebra Publication Serve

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
theorem Ans.named {k : String} {f : Form} {x v : Obj} (hk : primV k = .s k) (h : defs[k]? = some f.toV)
    (hf : Ans defs reg f x v) : Ans defs reg (.prim k) x v := by
  simp only [Ans, Form.toV] at *
  rw [hk, Den_def defs reg h]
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

/-- What the check at compile says. -/
theorem readable_reads {p : Plan} {one many whole : List Obj} (h : readable p one many whole = true) :
    (Phrased one ∧ Phrased many ∧ Phrased whole) ∧ ∀ r ∈ p.reads,
      (∀ j, r.1.pos = some j → (statement one (.q [.a r.1.ft, .n (j + 1)])).isSome ∧
        (statement many (.q [.a r.1.ft, .n (j + 1)])).isSome) ∧
      (r.1.pos = none → (statement whole (.a r.1.ft)).isSome) := by
  simp only [readable, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := phrased_fits h1
  have h2 := phrased_fits h2
  have h3 := phrased_fits h3
  refine ⟨⟨h1, h2, h3⟩, fun r hr => ?_⟩
  have := List.filter_eq_nil_iff.mp h4 r.1 (List.mem_map_of_mem hr)
  refine ⟨fun j hj => ?_, fun hj => ?_⟩
  · simp only [hj, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at this
    exact ⟨stated_statement h1 this.1, stated_statement h2 this.2⟩
  · simp only [hj, Bool.not_eq_true', Bool.not_eq_false] at this
    exact stated_statement h3 this

/-! ## What the store is asked -/

/-- Values as one text: each as quote writes it, between brackets. -/
def listText (quote : String → String) (xs : List String) : String :=
  "".intercalate ["[", ",".intercalate (xs.map quote), "]"]

/-- What is given of the store. The definitions the loop reads by are those the core writes over its indexes of
statements. SQLite answers the statement for a role and one value, and the statement for a role and several, with the
rows that have one of them there, and a fact type's own statement with all its rows; O is what the store holds. -/
structure Answered (defs : Defs) (reg : Reg) (one many whole : List Obj) (quote : String → String) (db : Obj)
    (w : String → Option Nat) (O : Fact → Prop) (role : String → Nat → List String → List (List String))
    (all : String → List (List String)) : Prop where
  roles : defs["app:roles"]? = some (Serve.readRolesF (Sql.keyed one)).toV
  roleSets : defs["app:roleSets"]? = some (readRoleSetsF (Sql.keyed many)).toV
  load : defs["app:load"]? = some (Sql.loadF (Sql.keyed whole)).toV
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

/-- The store as the loop sees it. -/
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

include hq

/-- The reader of roles asks the one statement its index holds for the role, with the value bound. -/
theorem readRolesF_run {ixs : List Obj} (fit : Phrased ixs) {k x sql : String} {n : Nat} {rows : List (List String)}
    (hs : statement ixs (.q [.a k, .n n]) = some sql) (few : rows.length < 2 ^ 62)
    (ask : Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q [.a x]]) (.q (rows.map row))) :
    Ans defs reg (Serve.readRolesF (Sql.keyed ixs)) (.q [db, .q [.q [.q [.a k, .n n], .a x]]]) (popObj (ddS (rows.map (k, ·)))) := by
  obtain ⟨⟨k', rest, more, found⟩, _⟩ := statement_found fit hs
  let ix := Sql.keyed ixs
  let X := Obj.q [db, .q [.q [.a k, .n n], .a x]]
  have at_ : Ans defs reg (.prim "theta:at_key") (.q [.q [.a k, .n n], ix]) (.q (.q (k' :: .a sql :: rest) :: more)) :=
    .pure hd rfl (by rw [evF_prim, JoinForm.prim_atKey]; exact found)
  have sel : Ans defs reg (.comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key")
      (.pair (.comp (.sel 1) (.sel 2)) (.const ix))))) X (.a sql) :=
    .comp hd (.comp hd (.comp hd (.pure hd rfl rfl) at_) (.pure (v := .q (k' :: .a sql :: rest)) hd rfl rfl))
      (.pure hd rfl rfl)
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
    Ans defs reg (.comp (.prim "implode") (.pair (.const (.a "")) (listF [.const (.a "["),
      .comp (.prim "implode") (.pair (.const (.a ",")) (.comp (.alpha (.prim "quote_str")) (.sel 3))), .const (.a "]")])))
      x (.a (listText quote xs)) := by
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
    (fit1 : Phrased one) (fit2 : Phrased many) {k : String} {j : Nat}
    (h1 : (statement one (.q [.a k, .n (j + 1)])).isSome) (h2 : (statement many (.q [.a k, .n (j + 1)])).isSome)
    (xs : List String) :
    Ans defs reg (readRoleSetsF (Sql.keyed many)) (.q [db, .q [.q [.a k, .n (j + 1)]], .q (xs.map .a)])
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
      (.named rfl h.roles (readRolesF_run hd hq fit1 h1 (h.fewAt _ _ _) (h.byOne _ _ _ h1 x)))
  · refine .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.comp hd (.pair hd
      (.pure (v := .q [.q [.a k, .n (j + 1)]]) hd rfl rfl) (listText_run hd h rfl)) (.pure hd rfl rfl)))
      (readRolesF_run hd hq fit2 h2 (h.fewAt _ _ _) (h.bySeveral _ _ _ h2 (x :: xs)))

omit hq in
/-- The reader of whole fact types asks the one statement its index holds. -/
theorem loadFactsF_run (h : Answered defs reg one many whole quote db w O role all)
    (fit : Phrased whole) {k : String} (hs : (statement whole (.a k)).isSome) :
    Ans defs reg Serve.loadFactsF (.q [db, .q [.a k]]) (popObj ((rowsStore role all).whole k)) := by
  obtain ⟨sql, hs⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨k', rest, more, found⟩, there⟩ := statement_found fit hs
  let ix := Sql.keyed whole
  have there : Ans defs reg (.comp (.prim "theta:has_key") (.pair (.sel 2) (.const ix))) (.q [db, .a k]) (tv true) :=
    .comp hd (.pure (v := .q [.a k, ix]) hd rfl rfl) (.pure hd rfl
      (by rw [evF_prim, JoinForm.prim_hasKey]; exact there))
  have at_ : Ans defs reg (.prim "theta:at_key") (.q [.a k, ix]) (.q (.q (k' :: .a sql :: rest) :: more)) :=
    .pure hd rfl (by rw [evF_prim, JoinForm.prim_atKey]; exact found)
  have sel : Ans defs reg (.comp (.sel 2) (.comp (Sql.planF ix) (.sel 2))) (.q [db, .a k]) (.a sql) :=
    .comp hd (.comp hd (.pure (v := .a k) hd rfl rfl) (.comp hd (.comp hd (.pure hd rfl rfl) at_)
      (.pure (v := .q (k' :: .a sql :: rest)) hd rfl rfl))) (.pure hd rfl rfl)
  have rows : Ans defs reg (Sql.loadF ix) (.q [db, .q [.a k]]) (.q [.q [.a k, .q ((all k).map row)]]) :=
    .comp hd (.pure (v := .q [.q [db, .a k]]) hd rfl rfl) (.one hd (.cond hd there (fun _ =>
      .pair hd (.pure hd rfl rfl) (.comp hd (.cons hd (.pure hd rfl rfl) (.cons hd sel (.cons hd
        (.pure (v := .q []) hd rfl rfl) (.nil hd)))) (h.ofAll _ _ hs))) fun h => by cases h))
  refine .comp hd (.comp hd (.named rfl h.load rows) (.one hd (v := popObj ((all k).map (k, ·))) ?_)) (.pure hd rfl (joined _))
  exact .comp hd (.pure hd rfl (by rw [evF_prim, prim_distl])) (.pure hd rfl (by
    rw [List.map_map, popObj, List.map_map]
    exact each_ev fun vs _ => rfl))

/-- **The loop's reads answer.** Where each read of the plan has its statements, the definitions the loop names answer
the facts the store holds. -/
theorem Answered.reads (h : Answered defs reg one many whole quote db w O role all) {p : Plan}
    (stated : readable p one many whole = true) : Reads defs reg p Serve.loadFactsF db (rowsStore role all) w := by
  obtain ⟨⟨fit1, fit2, fit3⟩, each⟩ := readable_reads stated
  refine ⟨fun r hr j hj xs _ => ?_, fun r hr hj => ?_, fun r _ xs f hf => ?_⟩
  · obtain ⟨h1, h2⟩ := (each r hr).1 j hj
    exact .named rfl h.roleSets (readRoleSetsF_run hd hq h fit1 fit2 h1 h2 xs)
  · exact loadFactsF_run hd h fit3 ((each r hr).2 hj)
  · simp only [Store.ask] at hf
    split at hf
    · obtain ⟨ho, hk, _⟩ := h.answers.held _ _ _ f hf
      exact hk ▸ h.wide _ _ ho
    · obtain ⟨ho, hk⟩ := h.answers.heldWhole _ f hf
      exact hk ▸ h.wide _ _ ho

/-- **A change is loaded from the store by what it reaches.** Nothing is assumed of the reads but what SQLite answers for
the plan's statements. -/
theorem change_loaded {p : Plan} {arity : List (String × Nat)}
    (h : Answered defs reg one many whole quote db (fun k => (widths arity)[k]?) O role all)
    (stated : readable p one many whole = true) (runs : p.runs arity = true) {E : List Fact}
    (wide : ∀ f ∈ E, (widths arity)[f.1]? = some f.2.length) {vs : List String} (among : Among p O E vs)
    (first : (started p E).length < 2 ^ 62)
    (small : ∀ j, (rounds p (rowsStore role all) j (startSpec p E)).Small p (rowsStore role all) ∧
      (rounds p (rowsStore role all) j (startSpec p E)).read.length < 2 ^ 62) :
    Reached defs reg p Serve.loadFactsF arity db O E vs
      (askedFor p (rowsStore role all) ((p.all vs).length + 1) (startSpec p E)) :=
  reachV_correct hd hq runs (h.reads hd hq stated) h.answers wide among first small

end

/-- What is proved of loading a change by what it reaches. -/
structure Correct (reg : Reg) : Prop where
  /-- the program answers all the change reaches, each value of each tag followed once -/
  loads : ∀ defs, type_of% (@change_loaded defs reg)
  /-- over what it loads the limited rules give the model, wherever a conclusion is asked for -/
  model : type_of% @limited_model
  /-- closing the conclusions asked for alone closes all of them -/
  selected : type_of% @limit_selected
  /-- a constraint's join gives the same new rows over what is loaded as over the populations -/
  judged : type_of% @verdict
  /-- the rows a join gives for a conclusion asked for are the population's -/
  rows : type_of% @row_same
  /-- the stored facts alike a changed one under a uniqueness constraint are loaded -/
  alike : type_of% @alike_read
  /-- and the rows a constraint compares are asked for together -/
  together : type_of% @wanted_alike
  /-- what breaks a uniqueness constraint that only warns, a pair of facts, is found over what is loaded -/
  pairs : type_of% @pairs_same
  /-- a plan checked with the joins that only warn is checked without them -/
  fewer : type_of% @ok_fewer

theorem correct (reg : Reg) : Correct reg :=
  ⟨fun defs => @change_loaded defs reg, limited_model, limit_selected, verdict, row_same, alike_read, wanted_alike,
    pairs_same, ok_fewer⟩

end Core.Reach
