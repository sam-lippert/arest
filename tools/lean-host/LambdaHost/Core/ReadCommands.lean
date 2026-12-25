import LambdaHost.Core.SubjectReads
/-
WHAT THE COMMANDS THAT READ THE STORE ANSWER.

  ask [tests]  each fact type a test ⟨1, name⟩ names, with its rows, where every test holds of it;
               tests that name none are answered each fact type's name with the link to its rows (askF_run)
  app:tools    each command that is served and has a Description, with its Description            (toolsF_run)

Each is said of the verb as it is served, over ⟨database, caller, arguments⟩, under the mu, and of a store that answers
its statements (Reach.Answered). What get answers is said in Core.SubjectReads.
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-- Keeping the members a test answers T for, of a list written as objects. -/
theorem filter_ev {α : Type} {p : Form} {enc : α → Obj} {b : α → Bool} {xs : List α}
    (h : ∀ a ∈ xs, evF p (enc a) = some (tv (b a))) :
    evF (.filter p) (.q (xs.map enc)) = some (.q ((xs.filter b).map enc)) := by
  rw [evF_filter _ _ fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rw [h a ha]; rfl]
  rw [List.filter_map]
  refine congrArg (fun l => some (Obj.q (List.map enc l))) (List.filter_congr fun a ha => ?_)
  rw [Function.comp_apply, h a ha, holds_tv]

/-! ## ask -/

/-- A fact type with its rows, as an answer tells them. -/
def popO (p : String × List (List String)) : Obj := .q [.a p.1, .q (p.2.map row)]

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}
include hd

omit hd in
/-- An index of statements has one for a key exactly where it answers so. -/
theorem statement_there {rows : List Obj} (fit : Phrased rows) (key : Obj) :
    hasKeyP (.q [key, Sql.keyed rows]) = some (tv (statement rows key).isSome) := by
  obtain ⟨ix, hix, look⟩ := Keyed.keyed_find rows
    (fun r hr => by obtain ⟨k, sql, rest, rfl⟩ := fit.2 r hr; exact ⟨_, _, rfl⟩) fit.1
  rw [Sql.keyed, hix, Option.getD_some, (look key).2]
  refine congrArg (fun b => some (tv b)) ?_
  cases hf : rows.find? fun r => Obj.beq (Keyed.headO r) key with
  | none =>
    rw [statement, hf, Option.bind_none, Option.isSome_none]
    exact List.any_eq_false.mpr (List.find?_eq_none.mp hf)
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    obtain ⟨k, sql, rest, rfl⟩ := fit.2 r hr
    rw [statement, hf]
    have same := List.find?_some hf
    exact List.any_eq_true.mpr ⟨_, hr, same⟩

/-- A fact type's rows as the store is asked for them: none of one it has no statement of. -/
def rowsOf (whole : List Obj) (all : String → List (List String)) (k : String) : List (List String) :=
  if (statement whole (.a k)).isSome then all k else []

/-- app:load answers each fact type named with its rows. -/
theorem load_run (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased whole) (ks : List String) :
    Ans defs reg (.prim "app:load") (.q [db, .q (ks.map .a)])
      (.q ((ks.map fun k => (k, rowsOf whole all k)).map popO)) := by
  refine .named rfl h.load ?_
  rw [List.map_map]
  refine .comp hd (.pure (v := .q (ks.map fun k => .q [db, .a k])) hd rfl
    (by rw [evF_prim, prim_distl, List.map_map]; rfl)) (.each hd fun k _ => ?_)
  let ix := Sql.keyed whole
  have there : Ans defs reg (.comp (.prim "theta:has_key") (.pair (.sel 2) (.const ix))) (.q [db, .a k])
      (tv (statement whole (.a k)).isSome) :=
    .comp hd (.pure (v := .q [.a k, ix]) hd rfl rfl) (.pure hd rfl
      (by rw [evF_prim, JoinForm.prim_hasKey]; exact statement_there fit _))
  refine .cond hd there (fun hs => ?_) fun hs => ?_
  · obtain ⟨sql, hs'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨⟨k', rest, more, found⟩, _⟩ := statement_found fit hs'
    have at_ : Ans defs reg (.prim "theta:at_key") (.q [.a k, ix]) (.q (.q (k' :: .a sql :: rest) :: more)) :=
      .pure hd rfl (by rw [evF_prim, JoinForm.prim_atKey]; exact found)
    have sel : Ans defs reg (.comp (.sel 2) (.comp (Sql.planF ix) (.sel 2))) (.q [db, .a k]) (.a sql) :=
      .comp hd (.comp hd (.pure (v := .a k) hd rfl rfl) (.comp hd (.comp hd (.pure hd rfl rfl) at_)
        (.pure (v := .q (k' :: .a sql :: rest)) hd rfl rfl))) (.pure hd rfl rfl)
    have : popO (k, rowsOf whole all k) = .q [.a k, .q ((all k).map row)] := by simp only [popO, rowsOf, hs, ite_true]
    rw [Function.comp_apply, this]
    exact .pair hd (.pure hd rfl rfl) (.comp hd (.cons hd (.pure hd rfl rfl) (.cons hd sel
      (.cons hd (.pure (v := .q []) hd rfl rfl) (.nil hd)))) (h.ofAll _ _ hs'))
  · have : popO (k, rowsOf whole all k) = .q [.a k, .q []] := by
      simp only [popO, rowsOf, hs, Bool.false_eq_true, ite_false, List.map_nil]
    rw [Function.comp_apply, this]
    exact .pure hd rfl rfl

end

/-- A test of ask: the part of a population it looks at, 1 its name and any other its rows, and the value it is to
have. -/
structure Test where
  part : Obj
  value : Obj

def Test.obj (t : Test) : Obj := .q [t.part, t.value]

/-- Whether it looks at the name. -/
def Test.byName (t : Test) : Bool := Obj.beq t.part (.a "1")

/-- Whether a population passes it. -/
def Test.fits (p : String × List (List String)) (t : Test) : Bool :=
  if t.byName then Obj.beq (.a p.1) t.value else Obj.beq (.q (p.2.map row)) t.value

/-- The fact types the tests name, of those that are shown. -/
def named (names : List String) (ts : List Test) : List String :=
  ((ts.filter Test.byName).map Test.value).filterMap fun
    | .a k => if names.contains k then some k else none
    | _ => none

/-- What ask answers. -/
def askSpec (all : String → List (List String)) (names : List String) (ts : List Test) : Obj :=
  if ts.any Test.byName then
    .q ((((named names ts).map fun k => (k, all k)).filter fun p => ts.all (Test.fits p)).map popO)
  else .q (names.map fun n => .q [.a n, .q [.a "ask", .q [.q [.q [.a "1", .a n]]]]])

theorem named_kept (names : List String) : ∀ vs : List Obj,
    vs.filter (fun v => (names.map Obj.a).any (Obj.beq v)) = (vs.filterMap fun
      | .a k => if names.contains k then some k else none
      | _ => none).map .a
  | [] => rfl
  | v :: vs => by
    rw [List.filter_cons, List.filterMap_cons, named_kept names vs]
    cases v with
    | a k =>
      rw [any_beq_atoms]
      by_cases h : k ∈ names <;> simp [h]
    | n k =>
      rw [show (names.map Obj.a).any (Obj.beq (.n k)) = false from List.any_eq_false.mpr fun y hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [Obj.beq]]
      rfl
    | q xs =>
      rw [show (names.map Obj.a).any (Obj.beq (.q xs)) = false from List.any_eq_false.mpr fun y hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [Obj.beq]]
      rfl

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}
include hd

/-- **ask answers the populations that pass every test**, of the fact types the tests name, and reads no other. -/
theorem askF_run (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased whole)
    (names : List String) (ts : List Test) (caller : Obj) (more : List Obj) :
    Ans defs reg (askF names) (.q [db, caller, .q (.q (ts.map Test.obj) :: more)])
      (askSpec (rowsOf whole all) names ts) := by
  let X := Obj.q [db, caller, .q (.q (ts.map Test.obj) :: more)]
  let byName : Form := .comp (.prim "eq") (.pair (.sel 1) (.const (.a "1")))
  have one_ : ∀ t : Test, evF byName t.obj = some (tv t.byName) := fun t => by
    rw [evF_comp, show evF (.pair (.sel 1) (.const (.a "1"))) t.obj = some (.q [t.part, .a "1"]) from rfl,
      Option.bind_some, evF_prim, prim_eq]
    rfl
  have mine : evF (.comp (.filter byName) (argF 1)) X = some (.q ((ts.filter Test.byName).map Test.obj)) := by
    rw [evF_comp, show evF (argF 1) X = some (.q (ts.map Test.obj)) from rfl, Option.bind_some]
    exact filter_ev fun t _ => one_ t
  have none : evF (.comp (.prim "null") (.comp (.filter byName) (argF 1))) X = some (tv !ts.any Test.byName) := by
    rw [evF_comp, mine, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
    congr 2
    rw [Bool.eq_iff_iff]
    simp [List.isEmpty_iff, List.filter_eq_nil_iff]
  refine .when (b := !ts.any Test.byName) hd rfl none (fun hb => ?_) fun hb => ?_
  · rw [askSpec, show ts.any Test.byName = false by simpa using hb]
    exact .const hd
  rw [askSpec, show ts.any Test.byName = true by simpa using hb]
  have ks : evF (.comp (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (.q (names.map .a))))))
      (.comp (.alpha (.sel 2)) (.comp (.filter byName) (argF 1)))) X = some (.q ((named names ts).map .a)) := by
    rw [evF_comp, evF_comp, mine, Option.bind_some, each_ev (enc := Test.obj) (out := Test.value) fun _ _ => rfl,
      Option.bind_some, named, ← named_kept, show ((ts.filter Test.byName).map Test.value) =
        ((ts.filter Test.byName).map Test.value).map id from (List.map_id _).symm]
    rw [filter_ev (enc := id) (b := fun v => (names.map Obj.a).any (Obj.beq v)) fun v _ => by
      rw [evF_comp, evF_pair, evF_prim, prim_id]
      exact prim_member v _]
    simp
  have pops := Ans.comp hd (.pair hd (.pure (f := .sel 1) (x := X) (v := db) hd rfl rfl) (.pure hd rfl ks))
    (load_run hd h fit _)
  let P := (named names ts).map fun k => (k, rowsOf whole all k)
  have each_ : Ans defs reg (.comp (.prim "distr") (.pair (.comp (.prim "app:load") (.pair (.sel 1)
      (.comp (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (.q (names.map .a))))))
        (.comp (.alpha (.sel 2)) (.comp (.filter byName) (argF 1)))))) (argF 1))) X
      (.q (P.map fun p => .q [popO p, .q (ts.map Test.obj)])) :=
    .comp hd (.pair hd pops (.pure (v := .q (ts.map Test.obj)) hd rfl rfl)) (.pure hd rfl (by
      rw [evF_prim, prim_distr, List.map_map]; rfl))
  let pass : Form := .cond (.comp byName (.sel 2))
    (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2))))
    (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2))))
  have passes : ∀ p t, evF pass (.q [popO p, Test.obj t]) = some (tv (Test.fits p t)) := by
    intro p t
    have hb : evF (.comp byName (.sel 2)) (.q [popO p, Test.obj t]) = some (tv t.byName) := one_ t
    rw [Test.fits]
    cases hn : t.byName with
    | true =>
      rw [hn] at hb
      rw [evF_cond_T _ _ _ _ hb, evF_comp, show evF (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2)))
        (.q [popO p, Test.obj t]) = some (.q [.a p.1, t.value]) from rfl, Option.bind_some, evF_prim, prim_eq]
      rfl
    | false =>
      rw [hn] at hb
      rw [evF_cond_F _ _ _ _ hb, evF_comp, show evF (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2)))
        (.q [popO p, Test.obj t]) = some (.q [.q (p.2.map row), t.value]) from rfl, Option.bind_some, evF_prim, prim_eq]
      rfl
  have keeps : ∀ p, evF (.comp (.prim "null") (.comp (.filter (.comp (.prim "not") pass)) (.prim "distl")))
      (.q [popO p, .q (ts.map Test.obj)]) = some (tv (ts.all (Test.fits p))) := by
    intro p
    rw [evF_comp, evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map,
      filter_ev (enc := (fun z => Obj.q [popO p, z]) ∘ Test.obj) (b := fun t => !Test.fits p t) fun t _ => by
        rw [Function.comp_apply, evF_comp, passes, Option.bind_some, evF_prim, prim_not],
      Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
    congr 2
    rw [Bool.eq_iff_iff]
    simp [List.isEmpty_iff, List.filter_eq_nil_iff]
  exact .comp hd (.comp hd each_ (.pure hd rfl (filter_ev fun p _ => keeps p)))
    (.pure hd rfl (each_ev fun _ _ => rfl))

end

/-! ## The commands a host lists -/

/-- The fact type a command is described in. -/
def describedIn : String := "FunctionHasDescription"

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg) {one many whole : List Obj}
  {quote : String → String} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
include hd hq

/-- **A host lists the commands that are served**, each as the store describes it: the rows of Function has Description
whose Function is one of them, each once. -/
theorem toolsF_run (h : Answered defs reg one many whole quote db w O role all)
    (h1 : (statement one (.q [.a describedIn, .n 1])).isSome)
    (h2 : (statement many (.q [.a describedIn, .n 1])).isSome) (served : List String) :
    Ans defs reg (toolsF served) db
      (.q (((rowsStore role all).role describedIn 0 served).map fun f => row f.2)) := by
  have asked : Ans defs reg (listF [.prim "id", .const (.q [.q [.a describedIn, .n 1]]),
      .const (.q (served.map .a))]) db (.q [db, .q [.q [.a describedIn, .n (0 + 1)]], .q (served.map .a)]) :=
    .cons hd (.pure hd rfl (by rw [evF_prim, prim_id])) (.cons hd (.const hd) (.cons hd (.const hd) (.nil hd)))
  refine .comp hd (.comp hd asked (.named rfl h.roleSets
    (readRoleSetsF_run hd hq h (j := 0) h1 h2 served))) (.pure hd rfl ?_)
  exact each_ev (enc := Fact.obj) (out := fun f => row f.2) fun f _ => prim_tl _ _

omit hd hq in
/-- Which rows those are. -/
theorem mem_tools (h : Answered defs reg one many whole quote db w O role all) (served : List String)
    (vs : List String) : (describedIn, vs) ∈ (rowsStore role all).role describedIn 0 served ↔
      O (describedIn, vs) ∧ valueAt? (describedIn, vs) (some 0) ∈ served := by
  constructor
  · intro hv
    have := h.answers.held _ _ _ _ hv
    exact ⟨this.1, this.2.2⟩
  · rintro ⟨ho, hv⟩
    exact h.answers.role _ _ _ _ ho rfl hv
end
end Core.Serve
