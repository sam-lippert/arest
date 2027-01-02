import LambdaHost.Core.Files
import LambdaHost.Core.MadeParts
import LambdaHost.Core.Quoted

/-! # SQLite as the store: its driver

What a program says of its store is where the map places each fact type: a definition named for the fact type, which is
an object of the kind kind:table (Sql.Place). What that kind makes of it answers what is asked of the fact type: all its
facts, those with one of some values at a role, and the steps that put one and that drop one. So the statements of a
store are in what makes them and not in the program, and a host may register another driver, which has other definitions
of these names. This one is SQLite's, in lambda/sqlite; it is proved here that what it answers is what SQLite answers to
the statements of the map (served). -/
DEFS_OF("../../../../lambda/sqlite", "kind:table", "file:values", "place entered.since");

namespace Core.Sql
open Mu Algebra Reach JoinForm Made Files

/-! ## Texts -/

/-- The texts that these forms answer, one after the other. -/
def textsF (xs : List Form) : Form := .comp (.prim "text:join") (listF xs)
/-- Over what answers a list of texts: one text, sep between each two. -/
def joinedF (sep : String) (xs : Form) : Form :=
  .comp (.prim "text:join") (.comp (.cond (.prim "null") (.prim "id")
    (.comp (.prim "tl") (.comp (.prim "concat") (.alpha (.pair (.const (.a sep)) (.prim "id")))))) xs)
def lit (s : String) : Form := .const (.a s)

/-- What these forms answer, each a text. -/
inductive Prints (x : Obj) : List Form → List String → Prop
  | nil : Prints x [] []
  | cons {f : Form} {fs : List Form} {s : String} {ss : List String} : evF f x = some (.a s) → Prints x fs ss → Prints x (f :: fs) (s :: ss)

theorem Prints.list {x : Obj} {fs : List Form} {ss : List String} (h : Prints x fs ss) : evF (listF fs) x = some (.q (ss.map .a)) := by
  induction h with
  | nil => rfl
  | cons hf _ ih => rw [listF, evF_comp, evF_pair, hf, ih]; rfl

theorem joins (ts : List String) : evF (.prim "text:join") (.q (ts.map .a)) = some (.a (String.join ts)) := by
  rw [evF_prim, Nested.prim_join, Nested.given_join]

theorem texts {x : Obj} {fs : List Form} {ss : List String} (h : Prints x fs ss) : evF (textsF fs) x = some (.a (String.join ss)) := by
  rw [textsF, evF_comp, h.list, Option.bind_some, joins]

theorem number (n : Nat) : evF (.prim "ntoa") (.n n) = some (.a (toString n)) := Nested.given_ntoa n

theorem second (o : Obj) (n : Nat) : evF (.comp (.prim "ntoa") (.sel 2)) (.q [o, .n n]) = some (.a (toString n)) := by
  rw [evF_comp, show evF (.sel 2) (.q [o, .n n]) = some (.n n) from rfl, Option.bind_some, number]

theorem join_from : ∀ (ss : List String) (a : String), ss.foldl (fun r s => r ++ s) a = a ++ String.join ss
  | [], a => by simp [String.join]
  | s :: ss, a => by rw [String.join, List.foldl_cons, List.foldl_cons, join_from ss, join_from ss ("" ++ s)]; simp [String.append_assoc]
theorem join_cons (s : String) (ss : List String) : String.join (s :: ss) = s ++ String.join ss := by
  rw [String.join, List.foldl_cons, join_from]; simp

theorem between (sep : String) : ∀ (t : String) (ts : List String),
    String.join (t :: ts.flatMap fun u => [sep, u]) = sep.intercalate (t :: ts)
  | t, [] => by simp [join_cons, String.join]
  | t, u :: ts => by
    rw [String.intercalate_cons_cons, ← between sep u ts]
    simp [join_cons, String.append_assoc]

theorem joined {x : Obj} {sep : String} {f : Form} {ts : List String} (h : evF f x = some (.q (ts.map .a))) :
    evF (joinedF sep f) x = some (.a (sep.intercalate ts)) := by
  rw [joinedF, evF_comp, evF_comp, h, Option.bind_some]
  cases ts with
  | nil => rw [evF_cond_T _ _ _ _ rfl, evF_prim, prim_id, Option.bind_some, List.map_nil, show (Obj.q []) = .q (([] : List String).map .a) from rfl, joins]; rfl
  | cons t ts =>
    have each_ : evF (.alpha (.pair (.const (.a sep)) (.prim "id"))) (.q ((t :: ts).map .a)) =
        some (.q (((t :: ts).map fun u => [Obj.a sep, .a u]).map .q)) := by
      rw [List.map_map]; exact evF_each _ fun _ _ => rfl
    rw [evF_cond_F _ _ _ _ rfl, evF_comp, evF_comp, each_, Option.bind_some, evF_prim, prim_concat, Option.bind_some,
      show evF (.prim "tl") _ = some (.q ((t :: ts.flatMap fun u => [sep, u]).map .a)) by
        simp [evF_prim, prim, List.flatMap_map, List.map_flatMap, List.flatMap_def, Function.comp_def]]
    rw [Option.bind_some, joins, between]

/-! ## The statements of a place -/

private def tab : Form := .sel 1
private def cols : Form := .sel 2
private def key : Form := .sel 3
private def column : Form := .comp (.sel 2) key
private def role : Form := .comp (.sel 1) key
private def whole : Form := .comp (.prim "null") key
/-- What tells that a grouped fact is there, after this word. -/
def presentF (word : String) : Form := .cond whole (lit "") (textsF [lit word, column, lit " IS NOT NULL"])
def readT : Form := textsF [lit "SELECT ", joinedF ", " cols, lit " FROM ", tab, presentF " WHERE "]
/-- Of ⟨place, ⟨column, role⟩⟩, the column. -/
def columnF : Form := .comp (.sel 1) (.sel 2)
def oneT : Form := textsF [.comp (textsF [lit "SELECT ", joinedF ", " cols, lit " FROM ", tab, lit " WHERE "]) (.sel 1), columnF, lit " = ?1",
  .comp (presentF " AND ") (.sel 1)]
def manyT : Form := textsF [.comp readT (.sel 1), .comp (.cond whole (lit " WHERE ") (lit " AND ")) (.sel 1), columnF,
  lit " IN (SELECT value FROM json_each(?1))"]
private def unary : Form := .comp (.prim "null") (.comp (.prim "tl") cols)
private def first : Form := eqF role (.const (.n 1))
/-- The table that its facts are put in. -/
private def into : Form := .sel 5
private def place : Form := .comp (.prim "ntoa") role
def putT : Form :=
  .cond whole
    (textsF [lit "INSERT OR IGNORE INTO ", into, lit " (", joinedF ", " cols, lit ") VALUES (",
      joinedF ", " (.comp (.alpha (textsF [lit "?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols)), lit ")"])
    (textsF [lit "INSERT INTO ", into, lit " (", into, lit ", ", column, lit ") VALUES (",
      .cond unary (lit "?1, 'T'") (textsF [lit "?", place, .cond first (lit ", ?2") (lit ", ?1")]),
      lit ") ON CONFLICT (", into, lit ") DO UPDATE SET ", column, lit " = excluded.", column])
def dropT : Form :=
  .cond whole
    (textsF [lit "DELETE FROM ", into, lit " WHERE ",
      joinedF " AND " (.comp (.alpha (textsF [.sel 1, lit " = ?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols))])
    (textsF [lit "UPDATE ", into, lit " SET ", column, lit " = NULL WHERE ", into, lit " = ?",
      .cond unary (lit "1") (textsF [place, lit " AND ", column, .cond first (lit " = ?2") (lit " = ?1")])])

/-! ### What they make -/

variable (p : Projection) {k into : String}

theorem commas_cols {f : Form} {x : Obj} (h : evF f x = some (.q (p.columns.map .a))) :
    evF (joinedF ", " f) x = some (.a (commas p.columns)) := joined h

theorem evF_whole : evF whole (p.obj k into) = some (tv p.group.isNone) := by
  obtain ⟨t, cs, g⟩ := p
  cases g with
  | none => rfl
  | some jc => rfl

theorem evF_present (word : String) : evF (presentF word) (p.obj k into) =
    some (.a (match p.group with | some (_, c) => word ++ c ++ " IS NOT NULL" | none => "")) := by
  have w := evF_whole p (k := k) (into := into)
  cases hg : p.group with
  | none => rw [hg] at w; rw [presentF, evF_cond_T _ _ _ _ w]; rfl
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [hg] at w
    have hc : evF column (p.obj k into) = some (.a c) := by
      show evF column (.q [.a p.table, .q (p.columns.map .a), match p.group with | some (j, c) => .q [.n (j + 1), .a c] | none => .q [], .a k, .a into]) = _
      rw [hg]; rfl
    rw [presentF, evF_cond_F _ _ _ _ w, texts (.cons rfl (.cons hc (.cons rfl .nil)))]
    simp [String.join, String.append_assoc]

/-- The statement that reads a fact type's facts is made from its place. -/
theorem evF_readT : evF readT (p.obj k into) = some (.a (p.selectCols p.columns)) := by
  rw [readT, texts (.cons rfl (.cons (commas_cols p rfl) (.cons rfl (.cons rfl (.cons (evF_present p _) .nil)))))]
  unfold Projection.selectCols
  cases p.group with
  | none => simp [String.join]; rfl
  | some jc => simp [String.join, String.append_assoc]; rfl

/-- The one that reads a role's facts of one value, and the one that reads those of a list of values in JSON. -/
theorem evF_oneT (c : String) (n : Obj) :
    evF oneT (.q [p.obj k into, .q [.a c, n]]) = some (.a (p.selectCols p.columns (some c))) := by
  have head' : evF (textsF [lit "SELECT ", joinedF ", " cols, lit " FROM ", tab, lit " WHERE "]) (p.obj k into) = _ :=
    texts (.cons rfl (.cons (commas_cols p rfl) (.cons rfl (.cons rfl (.cons rfl .nil)))))
  have head : evF (.comp (textsF [lit "SELECT ", joinedF ", " cols, lit " FROM ", tab, lit " WHERE "]) (.sel 1)) (.q [p.obj k into, .q [.a c, n]]) = _ := head'
  have tail : evF (.comp (presentF " AND ") (.sel 1)) (.q [p.obj k into, .q [.a c, n]]) = _ := evF_present p " AND "
  rw [oneT, texts (.cons head (.cons (show evF columnF (.q [p.obj k into, .q [.a c, n]]) = some (.a c) from rfl) (.cons rfl (.cons tail .nil))))]
  unfold Projection.selectCols
  cases p.group with
  | none => simp [String.join, String.append_assoc]; rfl
  | some jc => simp [String.join, String.append_assoc]; rfl

theorem evF_manyT (c : String) (n : Obj) :
    evF manyT (.q [p.obj k into, .q [.a c, n]]) = some (.a (p.among c)) := by
  have head : evF (.comp readT (.sel 1)) (.q [p.obj k into, .q [.a c, n]]) = _ := evF_readT p (k := k) (into := into)
  have word : evF (.comp (.cond whole (lit " WHERE ") (lit " AND ")) (.sel 1)) (.q [p.obj k into, .q [.a c, n]]) =
      some (.a (if p.group.isSome then " AND " else " WHERE ")) := by
    have w := evF_whole p (k := k) (into := into)
    show evF (.cond whole (lit " WHERE ") (lit " AND ")) (p.obj k into) = _
    cases hg : p.group with
    | none => rw [hg] at w; rw [evF_cond_T _ _ _ _ w]; rfl
    | some jc => rw [hg] at w; rw [evF_cond_F _ _ _ _ w]; rfl
  rw [manyT, texts (.cons head (.cons word (.cons (show evF columnF (.q [p.obj k into, .q [.a c, n]]) = some (.a c) from rfl) (.cons rfl .nil))))]
  simp [String.join, Projection.among, String.append_assoc]

/-- The parameters, and the columns with them. -/
theorem evF_params (small : p.columns.length < 2 ^ 62) :
    evF (joinedF ", " (.comp (.alpha (textsF [lit "?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols))) (p.obj k into) =
      some (.a (commas (p.columns.mapIdx fun i _ => param i))) := by
  have nums : evF (.comp numberedF cols) (p.obj k into) = some (.q (numbered (p.columns.map .a))) := evF_numberedF _ (by simpa using small)
  have each_ : evF (.comp (.alpha (textsF [lit "?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols)) (p.obj k into) =
      some (.q ((p.columns.mapIdx fun i _ => param i).map .a)) := by
    rw [evF_comp, nums, Option.bind_some, numbered, List.zipIdx_map, List.map_map, evF_each (g := fun x : String × Nat => .a (param x.2)) _ fun x _ => ?_]
    · rw [List.mapIdx_eq_zipIdx_map, List.map_map]; rfl
    · refine (texts (.cons rfl (.cons (second (.a x.1) (x.2 + 1)) .nil))).trans ?_
      simp [String.join, param]
  exact joined each_
theorem evF_tests (small : p.columns.length < 2 ^ 62) :
    evF (joinedF " AND " (.comp (.alpha (textsF [.sel 1, lit " = ?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols))) (p.obj k into) =
      some (.a (" AND ".intercalate (p.columns.mapIdx fun i c => s!"{c} = {param i}"))) := by
  have nums : evF (.comp numberedF cols) (p.obj k into) = some (.q (numbered (p.columns.map .a))) := evF_numberedF _ (by simpa using small)
  have each_ : evF (.comp (.alpha (textsF [.sel 1, lit " = ?", .comp (.prim "ntoa") (.sel 2)])) (.comp numberedF cols)) (p.obj k into) =
      some (.q ((p.columns.mapIdx fun i c => s!"{c} = {param i}").map .a)) := by
    rw [evF_comp, nums, Option.bind_some, numbered, List.zipIdx_map, List.map_map, evF_each (g := fun x : String × Nat => .a (s!"{x.1} = {param x.2}")) _ fun x _ => ?_]
    · rw [List.mapIdx_eq_zipIdx_map, List.map_map]; rfl
    · refine (texts (.cons rfl (.cons rfl (.cons (second (.a x.1) (x.2 + 1)) .nil)))).trans ?_
      simp [String.join, param, String.append_assoc]; rfl
  exact joined each_

theorem evF_key {j : Nat} {c : String} (hg : p.group = some (j, c)) : evF key (p.obj k into) = some (.q [.n (j + 1), .a c]) := by
  show some (match p.group with | some (j, c) => Obj.q [.n (j + 1), .a c] | none => .q []) = _
  rw [hg]
theorem evF_column {j : Nat} {c : String} (hg : p.group = some (j, c)) : evF column (p.obj k into) = some (.a c) := by
  rw [column, evF_comp, evF_key p hg]; rfl
theorem evF_role {j : Nat} {c : String} (hg : p.group = some (j, c)) : evF role (p.obj k into) = some (.n (j + 1)) := by
  rw [role, evF_comp, evF_key p hg]; rfl
theorem evF_place {j : Nat} {c : String} (hg : p.group = some (j, c)) : evF place (p.obj k into) = some (.a (toString (j + 1))) := by
  rw [place, evF_comp, evF_role p hg, Option.bind_some, number]
theorem evF_unary (some' : p.columns ≠ []) : evF unary (p.obj k into) = some (tv (decide (p.columns.length = 1))) := by
  show evF (.comp (.prim "null") (.comp (.prim "tl") cols)) (.q (.a p.table :: .q (p.columns.map .a) :: _)) = _
  cases h : p.columns with
  | nil => exact absurd h some'
  | cons c cs => cases cs <;> rfl
theorem evF_first {j : Nat} {c word : String} {v : Obj} (hg : p.group = some (j, c)) (hv : v = .a (word ++ param (1 - j))) :
    evF (.cond first (lit (word ++ "?2")) (lit (word ++ "?1"))) (p.obj k into) = some v := by
  have t : evF first (p.obj k into) = some (tv (j == 0)) := by
    rw [first, eqF, evF_comp, evF_pair, evF_role p hg]
    simp [evF_const, evF_prim, prim, Obj.beq]
  subst hv
  cases j with
  | zero => rw [evF_cond_T _ _ _ _ t]; rfl
  | succ j => rw [evF_cond_F _ _ _ _ t]; simp [param]; rfl

/-- **The statements that put a fact and that drop one are made from its fact type's place.** -/
theorem evF_putT (small : p.columns.length < 2 ^ 62) (some' : p.columns ≠ []) : evF putT (p.obj k into) = some (.a ({ p with table := into } : Projection).plan.put) := by
  have w := evF_whole p (k := k) (into := into)
  have params := evF_params p (k := k) (into := into) small
  cases hg : p.group with
  | none =>
    rw [hg] at w
    rw [putT, evF_cond_T _ _ _ _ w, texts (.cons rfl (.cons rfl (.cons rfl (.cons (commas_cols p rfl)
      (.cons rfl (.cons params (.cons rfl .nil)))))))]
    simp [Projection.plan, hg, String.join, String.append_assoc]; rfl
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [hg] at w
    have hc := evF_column p (k := k) (into := into) hg
    have hu := evF_unary p (k := k) (into := into) some'
    have slots : evF (.cond unary (lit "?1, 'T'") (textsF [lit "?", place, .cond first (lit ", ?2") (lit ", ?1")])) (p.obj k into) =
        some (.a (if p.columns.length = 1 then "?1, 'T'" else param j ++ ", " ++ param (1 - j))) := by
      by_cases one : p.columns.length = 1
      · rw [show decide (p.columns.length = 1) = true by simpa using one] at hu
        rw [evF_cond_T _ _ _ _ hu, ite_eq_left one]; rfl
      · rw [show decide (p.columns.length = 1) = false by simpa using one] at hu
        rw [evF_cond_F _ _ _ _ hu, ite_eq_right one]
        have two : evF (.cond first (lit ", ?2") (lit ", ?1")) (p.obj k into) = some (.a (", " ++ param (1 - j))) := evF_first p (word := ", ") hg rfl
        rw [texts (.cons rfl (.cons (evF_place p hg) (.cons two .nil)))]
        simp [String.join, param, String.append_assoc]
    rw [putT, evF_cond_F _ _ _ _ w, texts (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons hc
      (.cons rfl (.cons slots (.cons rfl (.cons rfl (.cons rfl (.cons hc (.cons rfl (.cons hc .nil))))))))))))))]
    by_cases one : p.columns.length = 1
    · simp [Projection.plan, hg, one, String.join, String.append_assoc]; rfl
    · simp [Projection.plan, hg, one, String.join, String.append_assoc]; rfl
theorem evF_dropT (small : p.columns.length < 2 ^ 62) (some' : p.columns ≠ []) : evF dropT (p.obj k into) = some (.a ({ p with table := into } : Projection).plan.drop) := by
  have w := evF_whole p (k := k) (into := into)
  have tests := evF_tests p (k := k) (into := into) small
  cases hg : p.group with
  | none =>
    rw [hg] at w
    rw [dropT, evF_cond_T _ _ _ _ w, texts (.cons rfl (.cons rfl (.cons rfl (.cons tests .nil))))]
    simp [Projection.plan, hg, String.join, String.append_assoc]; rfl
  | some jc =>
    obtain ⟨j, c⟩ := jc
    rw [hg] at w
    have hc := evF_column p (k := k) (into := into) hg
    have hu := evF_unary p (k := k) (into := into) some'
    have slots : evF (.cond unary (lit "1") (textsF [place, lit " AND ", column, .cond first (lit " = ?2") (lit " = ?1")])) (p.obj k into) =
        some (.a (if p.columns.length = 1 then "1" else toString (j + 1) ++ " AND " ++ c ++ " = " ++ param (1 - j))) := by
      by_cases one : p.columns.length = 1
      · rw [show decide (p.columns.length = 1) = true by simpa using one] at hu
        rw [evF_cond_T _ _ _ _ hu, ite_eq_left one]; rfl
      · rw [show decide (p.columns.length = 1) = false by simpa using one] at hu
        rw [evF_cond_F _ _ _ _ hu, ite_eq_right one]
        have two : evF (.cond first (lit " = ?2") (lit " = ?1")) (p.obj k into) = some (.a (" = " ++ param (1 - j))) := evF_first p (word := " = ") hg rfl
        rw [texts (.cons (evF_place p hg) (.cons rfl (.cons hc (.cons two .nil))))]
        simp [String.join, String.append_assoc]
    rw [dropT, evF_cond_F _ _ _ _ w, texts (.cons rfl (.cons rfl (.cons rfl (.cons hc (.cons rfl (.cons rfl
      (.cons rfl (.cons slots .nil))))))))]
    by_cases one : p.columns.length = 1
    · simp [Projection.plan, hg, one, String.join, String.append_assoc]; rfl
    · simp [Projection.plan, hg, one, String.join, param, String.append_assoc]; rfl


/-! ## What is made -/

/-- What the database answers to a statement, of ⟨what is asked, database, …⟩. -/
def askedF (sql : String) (ps : Form) : Form := .comp (.prim "sqlite:query") (listF [.sel 2, .const (.a sql), ps])
/-- The facts that have one of some values at a role, of ⟨at, database, role, values⟩, the values as valuesF prepares them:
one value is asked for by itself, and several as a list in JSON. -/
def amongF (one many : String) : Form :=
  let values := Form.comp (.sel 2) (.sel 4)
  .cond (eqF (.comp (.sel 1) (.sel 4)) (.const (.a "one"))) (askedF one values) (askedF many values)
/-- Each role by its number. -/
def rolesF : List (Nat × String × String) → Form
  | [] => nilF
  | (n, one, many) :: rs => .cond (eqF (.sel 3) (.const (.n n))) (amongF one many) (rolesF rs)
/-- The step that a statement is at values, under no guard, with the fact type that it changes, for whoever watches the
store. -/
def stepAt (sql k : String) : Form := listF [.const (.a "put"), .const (.a sql), .sel 2, .const (.a ""), .const (.a k)]
def is (op : String) : Form := eqF (.sel 1) (.const (.a op))

/-- The roles of a place, each with its two statements. -/
def Projection.reads (p : Projection) : List (Nat × String × String) :=
  p.columns.mapIdx fun i c => (i + 1, p.selectCols p.columns (some c), p.among c)

/-- What a fact type's place answers. -/
def Projection.servedF (p : Projection) (k into : String) : Form :=
  let w : Projection := { p with table := into }
  .cond (is "at") (.cond (.comp (.prim "null") (.sel 4)) nilF (rolesF p.reads))
    (.cond (is "read") (askedF (p.selectCols p.columns) nilF)
      (.cond (is "put") (stepAt w.plan.put k) (stepAt w.plan.drop k)))

/-! ## What makes it -/

/-- What a maker of a text makes the statement of, which is asked of the database. -/
def bAsked (sql ps : Form) : Form :=
  bComp (.const (.a "sqlite:query")) (listF [.const (.a "CONS"), .const (.n 2), bConst sql, .const ps.lam])
def bAmong (one many : Form) : Form :=
  let values := Form.comp (.sel 2) (.sel 4)
  bCond (.const (eqF (.comp (.sel 1) (.sel 4)) (.const (.a "one"))).lam) (bAsked one values) (bAsked many values)
/-- Over ⟨place, ⟨column, role⟩⟩: the test of the role, and what answers it. -/
def roleM : Form :=
  .pair (bComp (.const (.a "eq")) (bPair (.const (.n 3)) (bConst (.comp (.sel 2) (.sel 2))))) (bAmong oneT manyT)
def rolesM : Form :=
  .comp (rightF roleM (listF [.const (.a "COND"), .comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .sel 2]) nilF.lam)
    (.comp (.prim "distl") (.pair (.prim "id") (.comp numberedF (.sel 2))))
def bStep (sql : Form) : Form :=
  listF [.const (.a "CONS"), .const (con (.a "put")), bConst sql, .const (.n 2), .const (con (.a "")), bConst (.sel 4)]
/-- What the kind makes of a place. -/
def tableM : Form :=
  bCond (.const (is "at").lam) (bCond (.const (Form.comp (.prim "null") (.sel 4)).lam) (.const nilF.lam) rolesM)
    (bCond (.const (is "read").lam) (bAsked readT nilF) (bCond (.const (is "put").lam) (bStep putT) (bStep dropT)))


theorem mk_asked {x : Obj} {b : Form} {sql : String} (ps : Form) (h : evF b x = some (.a sql)) : Makes x (bAsked b ps) (askedF sql ps) := by
  have args : evF (listF [.const (.a "CONS"), .const (.n 2), bConst b, .const ps.lam]) x = some (listF [.sel 2, .const (.a sql), ps]).lam := by
    rw [lam_listF, evF_listF]
    simp [evF_const, ev_const h, lst, Form.lam]
  exact (ev_comp rfl args).trans (by rw [askedF, lam_comp _ _ (.inr (by simp))]; rfl)

theorem mk_roles (p : Projection) (k into : String) (small : p.columns.length < 2 ^ 62) : Makes (p.obj k into) rolesM (rolesF p.reads) := by
  have pairs : evF (.comp (.prim "distl") (.pair (.prim "id") (.comp numberedF (.sel 2)))) (p.obj k into) =
      some (.q (p.columns.zipIdx.map fun (c, i) => .q [p.obj k into, .q [.a c, .n (i + 1)]])) := by
    have nums : evF (.comp numberedF (.sel 2)) (p.obj k into) = some (.q (numbered (p.columns.map .a))) := evF_numberedF _ (by simpa using small)
    rw [evF_comp, evF_pair, nums, evF_prim, prim_id]
    simp only [Option.bind_eq_bind, Option.bind_some, evF_prim]
    rw [prim_distl, numbered, List.zipIdx_map, List.map_map, List.map_map]; rfl
  have reads : p.reads = p.columns.zipIdx.map fun (c, i) => (i + 1, p.selectCols p.columns (some c), p.among c) := by
    rw [Projection.reads, List.mapIdx_eq_zipIdx_map]
  rw [Makes, rolesM, evF_comp, pairs, Option.bind_some, reads]
  refine evF_rightF (e := fun x : String × Nat => .q [p.obj k into, .q [.a x.1, .n (x.2 + 1)]])
    (g := fun x => .q [(eqF (.sel 3) (.const (.n (x.2 + 1)))).lam, (amongF (p.selectCols p.columns (some x.1)) (p.among x.1)).lam])
    (r := fun ys => (rolesF (ys.map fun x => (x.2 + 1, p.selectCols p.columns (some x.1), p.among x.1))).lam) _ (fun x _ => ?_) rfl fun x ys => ?_
  · have two : Makes (.q [p.obj k into, .q [.a x.1, .n (x.2 + 1)]]) (bAmong oneT manyT) (amongF (p.selectCols p.columns (some x.1)) (p.among x.1)) :=
      .cond .lit (mk_asked _ (evF_oneT p _ _)) (mk_asked _ (evF_manyT p _ _))
    rw [roleM, evF_pair, two]
    rfl
  · rfl

theorem mk_step {p : Projection} {k into : String} {b : Form} {sql : String} (h : evF b (p.obj k into) = some (.a sql)) : Makes (p.obj k into) (bStep b) (stepAt sql k) := by
  have name : evF (.sel 4) (p.obj k into) = some (.a k) := rfl
  rw [Makes, bStep, stepAt, lam_listF, evF_listF]
  simp [evF_const, ev_const h, ev_const name, lst, Form.lam, nilF]

/-- **What the kind makes of a fact type's place is what answers for the fact type**, by the statements of its plan. -/
theorem mk_table (p : Projection) (k into : String) (small : p.columns.length < 2 ^ 62) (some' : p.columns ≠ []) :
    Makes (p.obj k into) tableM (p.servedF k into) :=
  .cond .lit (.cond .lit .lit (mk_roles p k into small)) (.cond .lit (mk_asked _ (evF_readT p))
    (.cond .lit (mk_step (evF_putT p small some')) (mk_step (evF_dropT p small some'))))

/-! ## The values asked for, and what was entered since -/

/-- Values, once for every role that they are asked of: none, one by itself, or several as a list in JSON. -/
def valuesF : Form :=
  .cond (.prim "null") nilF (.cond (.comp (.prim "null") (.prim "tl")) (.pair (.const (.a "one")) (.prim "id"))
    (.pair (.const (.a "many")) (listF [listTextF (.prim "id")])))

/-- The place of what was entered since the store was built, whose facts are put and dropped as one list in JSON. -/
def sinceServedF : Form :=
  .cond (is "read") (askedF sincePlan.read nilF) (.cond (is "put") (stepAt sincePlan.put since) (stepAt sincePlan.drop since))

/-- **The driver**: what lambda/sqlite says. -/
def driver : List (String × V) :=
  [("kind:table", tableM.lam.toV), ("file:values", valuesF.lam.toV), (Files.named since, sinceServedF.lam.toV)]

set_option maxRecDepth 20000 in
/-- The file says what is proved here. -/
theorem table_file : L.«kind:table» = tableM.lam.toV := rfl
theorem values_file : L.«file:values» = valuesF.lam.toV := rfl
-- Its statements quote a fixed name, which the kernel doesn't reduce, so the third is compared as the build runs.
#guard toString (repr L.«place entered.since») == toString (repr sinceServedF.lam.toV)
#guard driver.map (·.1) == ["kind:table", "file:values", "place entered.since"]

/-- What the statements ask of a place: a column for each of its roles, no more than a number counts. -/
def Place.fits (x : Place) : Bool := !x.reads.columns.isEmpty && decide (x.reads.columns.length < 2 ^ 62)

/-- A step of a program: a statement at a fact's values, each bound as its text, and the fact type. -/
def stepO (sql : String) (f : Fact) : Obj := .q [.a "put", .a sql, .q (f.2.map .a), .a "", .a f.1]

/-- Values as one text: each as quote_str writes it, between brackets. -/
def listText (xs : List String) : String := "".intercalate ["[", ",".intercalate (xs.map Quoted.quote), "]"]
def boundO : List String → Obj
  | [] => .q []
  | [x] => .q [.a "one", .q [.a x]]
  | xs => .q [.a "many", .q [.a (listText xs)]]

/-! ## What it answers -/

section
variable {defs : Defs} {reg : Reg}

/-- A table has the driver's definitions. -/
def Driven (defs : Defs) (reg : Reg) : Prop := ∀ p ∈ driver, Den defs reg (.s p.1) = Den defs reg p.2

/-- A definition of a program that says where a fact type is stands for what answers for the fact type. -/
theorem place_stands (hB : OnBase defs) (hv : Driven defs reg) {x : Place} (fits : x.fits = true)
    (said : Den defs reg (.s (Files.named x.ft)) = Den defs reg (madeV "kind:table" x.obj)) :
    Reach.Stands defs reg (Files.named x.ft) (x.reads.servedF x.ft x.into) := by
  simp only [Place.fits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at fits
  exact said.trans (made_means hB.coreDefs (ext_some hB made_core) ((hv _ (.head _)).trans (Den_lam hB.baseDefs _)) rfl (mk_table x.reads x.ft x.into fits.2 fits.1))

variable (hd : CoreDefs defs)
include hd

theorem asked_run {sql : String} {ps : Form} {X op db v ys : Obj} {xs : List Obj} (hX : X = .q (op :: db :: xs)) (hp : evF ps X = some ys)
    (pure_ : ps.usesDedup = false) (h : Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, ys]) v) : Ans defs reg (askedF sql ps) X v := by
  subst hX
  exact .comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.const hd) (.cons hd (.pure hd pure_ hp) (.nil hd)))) h

theorem evF_is (op kind : String) (xs : List Obj) : evF (is kind) (.q (.a op :: xs)) = some (tv (op == kind)) := by
  simp [is, eqF, evF_comp, evF_pair, evF_sel, evF_const, evF_prim, prim, Obj.beq]

/-- The values as they are asked for. -/
theorem values_run (himp : defs["implode"]? = none) (quoted : ∀ x, Den defs reg (.s "quote_str") (.s x) = some (.s (Quoted.quote x))) (xs : List String) :
    Ans defs reg valuesF (.q (xs.map .a)) (boundO xs) := by
  have join : ∀ (sep : String) (ys : List String),
      Ans defs reg (.prim "implode") (.q [.a sep, .q (ys.map .a)]) (.a (sep.intercalate ys)) := by
    intro sep ys
    have := prim_implode sep (ys.map V.s) (by simp [isAtomV])
    simp only [Ans, Form.toV, show primV "implode" = .s "implode" from rfl]
    rw [Den_prim defs reg himp (by decide), show (Obj.q [.a sep, .q (ys.map .a)]).toV =
      .q #[.s sep, .q (ys.map V.s).toArray] by simp only [toV_q, List.map_cons, List.map_nil, List.map_map]; rfl,
      primOr, this]
    simp [Except.toOption, txt, Function.comp_def, Obj.toV]
  cases xs with
  | nil => exact .when (b := true) hd rfl rfl (fun _ => .const hd) (fun h => by cases h)
  | cons x xs =>
    refine .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => ?_
    cases xs with
    | nil => exact .when (b := true) hd rfl rfl (fun _ => .pair hd (.const hd) (.pure hd rfl rfl)) (fun h => by cases h)
    | cons y ys =>
      refine .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .pair hd (.const hd) (.cons hd ?_ (.nil hd))
      have each_ := Ans.comp hd (.pure (f := .prim "id") (x := .q ((x :: y :: ys).map .a)) hd rfl (by rw [evF_prim, prim_id]))
        (.each (f := .prim "quote_str") (enc := Obj.a) (out := .a ∘ Quoted.quote) hd fun x _ => quoted x)
      rw [← List.map_map] at each_
      exact .comp hd (.pair hd (.const hd) (.cons hd (.const hd) (.cons hd (.comp hd (.pair hd (.const hd) each_)
        (join "," _)) (.cons hd (.const hd) (.nil hd))))) (join "" ["[", ",".intercalate ((x :: y :: ys).map Quoted.quote), "]"])

theorem roles_run {X v : Obj} {n : Nat} {one many : String} (hn : evF (.sel 3) X = some (.n n)) (h : Ans defs reg (amongF one many) X v) :
    ∀ rs : List (Nat × String × String), rs.find? (·.1 == n) = some (n, one, many) → Ans defs reg (rolesF rs) X v
  | [], f => by cases f
  | (m, o, t) :: rs, f => by
    have test : evF (eqF (.sel 3) (.const (.n m))) X = some (tv (m == n)) := by
      rw [eqF, evF_comp, evF_pair, hn, evF_const]
      simp [evF_prim, prim, Obj.beq, Bool.beq_comm, eq_comm]
    refine .when (b := m == n) hd rfl test (fun e => ?_) fun e => ?_
    · rw [List.find?_cons, e] at f
      cases f; exact h
    · rw [List.find?_cons, e] at f
      exact roles_run hn h rs f

omit hd in
theorem reads_find (p : Projection) {j : Nat} {c : String} (hc : p.columns[j]? = some c) :
    p.reads.find? (·.1 == j + 1) = some (j + 1, p.selectCols p.columns (some c), p.among c) := by
  rw [Projection.reads, List.find?_eq_some_iff_getElem]
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hc
  refine ⟨by simp, j, by simpa using h, by simp [e], fun i hi => ?_⟩
  simp; omega

/-- **The facts that have one of these values at a role** are what SQLite answers to the statement of the role. -/
theorem at_served (p : Projection) {k into : String} {db : Obj} {j : Nat} {c : String} (hc : p.columns[j]? = some c) {rows : List String → Obj}
    (none_ : rows [] = .q [])
    (one : ∀ x, Ans defs reg (.prim "sqlite:query") (.q [db, .a (p.selectCols p.columns (some c)), .q [.a x]]) (rows [x]))
    (many : ∀ xs, Ans defs reg (.prim "sqlite:query") (.q [db, .a (p.among c), .q [.a (listText xs)]]) (rows xs)) (xs : List String) :
    Ans defs reg (p.servedF k into) (.q [.a "at", db, .n (j + 1), boundO xs]) (rows xs) := by
  refine .when (b := true) hd rfl rfl (fun _ => ?_) (fun h => by cases h)
  cases xs with
  | nil => rw [none_]; exact .when (b := true) hd rfl rfl (fun _ => .const hd) (fun h => by cases h)
  | cons x xs =>
    refine .when (b := false) hd rfl (by cases xs <;> rfl) (fun h => by cases h) fun _ => ?_
    refine roles_run hd rfl ?_ _ (reads_find p hc)
    cases xs with
    | nil => exact .when (b := true) hd rfl rfl (fun _ => asked_run hd rfl rfl rfl (one x)) (fun h => by cases h)
    | cons y ys => exact .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => asked_run hd rfl rfl rfl (many _)

theorem read_served (p : Projection) {k into : String} {db v : Obj}
    (h : Ans defs reg (.prim "sqlite:query") (.q [db, .a (p.selectCols p.columns), .q []]) v) :
    Ans defs reg (p.servedF k into) (.q [.a "read", db]) v :=
  .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .when (b := true) hd rfl rfl (fun _ => asked_run hd rfl rfl rfl h)
    (fun h => by cases h)

/-- The steps of a fact are its statements at its values. -/
theorem steps_served (x : Place) (vs : List Obj) :
    Ans defs reg (x.reads.servedF x.ft x.into) (.q [.a "put", .q vs]) (.q [.a "put", .a x.plan.put, .q vs, .a "", .a x.ft]) ∧
      Ans defs reg (x.reads.servedF x.ft x.into) (.q [.a "drop", .q vs]) (.q [.a "put", .a x.plan.drop, .q vs, .a "", .a x.ft]) :=
  ⟨.when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .when (b := false) hd rfl rfl (fun h => by cases h) fun _ =>
      .when (b := true) hd rfl rfl (fun _ => .pure hd rfl rfl) (fun h => by cases h),
    .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .when (b := false) hd rfl rfl (fun h => by cases h) fun _ =>
      .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .pure hd rfl rfl⟩
theorem steps_since (vs : List Obj) :
    Ans defs reg sinceServedF (.q [.a "put", .q vs]) (.q [.a "put", .a sincePlan.put, .q vs, .a "", .a since]) ∧
      Ans defs reg sinceServedF (.q [.a "drop", .q vs]) (.q [.a "put", .a sincePlan.drop, .q vs, .a "", .a since]) :=
  ⟨.pure hd rfl rfl, .pure hd rfl rfl⟩

end
end Core.Sql
