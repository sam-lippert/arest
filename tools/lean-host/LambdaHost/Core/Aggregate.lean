import LambdaHost.Core.Fn
import LambdaHost.Core.Extreme
import LambdaHost.Core.UCInc
/-
AN AGGREGATE, AS BACKUS'S INSERT. A sentence `V is the count of N where ...`, `V is the sum of N where ...`,
`V is the max of N where ...` or `V is the min of N where ...` derives, for each group of what its head says beside V,
one fact whose V is a fold of the group's values (Halpin's aggregate derivation). Its clauses are a join rule (Join.JRule) whose consequent lists the group's key, then the value folded,
then every other value its legs bind, so the join's distinct rows are the distinct bindings of everything the clauses
bind (ARule.rows). A count, a greatest and a least fold the group's distinct values and a sum every binding's value, as lambda's derive and
its SQL do: over the distinct values of everything the clauses bind, by what the head says beside the result.

A CALCULATED VALUE IS A FOLD OF ONE ROW. A rule may bind a role of its head to a value calculated from what its clauses
bind (`Supplier owes Amount1 if ... and Amount1 is that Amount2 times that Share`): a path function whose scope is the
row, where an aggregate's scope is the group (Curland, Halpin and Stirewalt 2009, 3.2). So it is an ARule whose fold is
the function (AggOp.calc) and each of whose rows is a group of its own: the row's values past the key are what the
function is applied to, and a row the function answers the empty sequence for, as a division by zero, derives nothing.
Its head stands above what it reads, so no value-introducing rule lies on a cycle, as the paper's Lemma 1 asks.

The fold is a form. A greatest is the insert of the greater of two values and a least that of the lesser, in an order
of all values (Compare.rank), so each is one of the group's own values, whatever their order (sym_max, sym_min). A
count is ntoa ∘ length; a sum is value:text ∘ /(value:text_add), Backus's insert (11.2.4) of
lambda's arithmetic by the type each value carries. ntoa, value:text and value:add are operations the mu implements
and the core takes on its word (Core.Tables): no theorem here says what they answer, and a group whose fold answers no
text derives no fact (ARule.fact?).

The aggregate's form (aggF) computes the groups with Backus's forms over the rule's own form (compileJR): the rows
each once, by theta:dedup, or past its size bound by an insert that keeps a row an accumulated list lacks (onceF); the keys each once, likewise; the rows keyed once by their key (theta:keyed), and each
key's group the rows it finds among them by halving (theta:at_key), in their order; its values the value column,
folded. Past the rows theta:keyed numbers (2^62), each key is paired with every row instead (distr) and its group is
the rows whose key it is (distl, a filter). aggF_correct: where the fold answers a text on every group
(ARule.answers), the form answers exactly the facts the aggregate derives, either way.
-/

namespace Core.Agg
open Join JoinForm

/-- What an aggregate folds its group's values to: their number, their sum, their average, the greatest or the least of
them; or what a function a predicate carries answers for the values of one row (Core.Fn), named by its text. -/
inductive AggOp where
  | count
  | sum
  | avg
  | max
  | min
  | calc (f : String)
deriving DecidableEq, Repr

/-- Whether each row is a group of its own, as a calculated value's is. -/
def AggOp.single : AggOp → Bool
  | .calc _ => true
  | _ => false

/-- An aggregate: the fact type it derives, the join its clauses are (whose consequent lists the group's key, the
value folded, and every other value the legs bind), the key's width, where the fold's answer stands among the head's
values, and what it folds the values to. -/
structure ARule where
  head : String
  jr : JRule
  nkey : Nat
  pos : Nat
  op : AggOp
deriving DecidableEq, Repr

/-- A count: the number of distinct values, as a numeral. -/
def countF : Form := .comp (.prim "ntoa") (.prim "length")

/-- A sum: the values folded by lambda's addition, each step's answer a text, and the last read as one. -/
def sumF : Form := .comp (.prim "value:text") (.insert (.prim "value:text_add"))

/-- An average: the sum over the number of the values, as a quotient of two values is (value:over). -/
def avgF : Form := .comp (.prim "value:over") (.pair sumF countF)

/-- What an average answers is what its values' sum over their number does. -/
theorem evF_avgF (x : Obj) : evF avgF x = (evF sumF x).bind fun s => (evF countF x).bind fun n =>
    prim "value:over" (.q [s, n]) := by
  rw [avgF, evF_comp, evF_pair]
  cases evF sumF x with
  | none => simp only [Option.bind_none]
  | some s => cases evF countF x <;> simp only [Option.bind_none, Option.bind_some, evF_prim]

/-- The fold of an aggregate's operation. -/
def AggOp.fold : AggOp → Form
  | .count => countF
  | .sum => sumF
  | .avg => avgF
  | .max => Compare.maxF
  | .min => Compare.minF
  | .calc f => Fn.formOf f

/-- The aggregate's fold. -/
def ARule.fold (a : ARule) : Form := a.op.fold

/-- Well formed: the consequent holds the key and the value. -/
def ARule.WF (a : ARule) : Prop := a.nkey < a.jr.out.length

/-- The rows of the join, each once. -/
def ARule.rows (a : ARule) (P : List Fact) : List (List String) := ddS ((Join.derive P a.jr).map (·.2))

/-- The groups' keys, each once. -/
def ARule.keys (a : ARule) (P : List Fact) : List (List String) := ddS ((a.rows P).map (·.take a.nkey))

/-- A group's values: the value of each row whose key it is. -/
def ARule.vals (a : ARule) (P : List Fact) (k : List String) : List String :=
  ((a.rows P).filter fun r => decide (k = r.take a.nkey)).filterMap (·[a.nkey]?)

/-- The head's values: the key, with the fold's answer at its place. -/
def ARule.place (a : ARule) (k : List String) (s : String) : List String := k.take a.pos ++ s :: k.drop a.pos

/-- A group's fact, where its fold answers a text. -/
def ARule.fact? (a : ARule) (P : List Fact) (k : List String) : Option Fact :=
  match evF a.fold (.q ((a.vals P k).map .a)) with
  | some (.a s) => some (a.head, a.place k s)
  | _ => none

/-- A row's fact, where the function answers a text for the values past its key. -/
def ARule.rowFact? (a : ARule) (r : List String) : Option Fact :=
  match evF a.fold (row (r.drop a.nkey)) with
  | some (.a s) => some (a.head, a.place (r.take a.nkey) s)
  | _ => none

/-- Whether the function answers for a row: a text, or the empty sequence where it has no value. -/
def ARule.rowAnswers (a : ARule) (r : List String) : Bool :=
  match evF a.fold (row (r.drop a.nkey)) with
  | some (.a _) | some (.q []) => true
  | _ => false

/-- What the aggregate derives over P: each group's fact, or for a calculated value each row's. -/
def ARule.derive (a : ARule) (P : List Fact) : List Fact :=
  if a.op.single then (a.rows P).filterMap a.rowFact? else (a.keys P).filterMap (a.fact? P)

/-- Whether the fold answers a text on every group, or the function answers for every row. -/
def ARule.answers (a : ARule) (P : List Fact) : Bool :=
  if a.op.single then (a.rows P).all a.rowAnswers else (a.keys P).all fun k => (a.fact? P k).isSome

/-- The facts of a key: its group's, or those of the rows it leads. -/
def ARule.facts (a : ARule) (P : List Fact) (k : List String) : List Fact :=
  if a.op.single then ((a.rows P).filter fun r => decide (k = r.take a.nkey)).filterMap a.rowFact?
  else (a.fact? P k).toList

/-- What an aggregate derives is what its keys' facts are. -/
theorem mem_derive {a : ARule} {P : List Fact} {f : Fact} :
    f ∈ a.derive P ↔ ∃ k ∈ a.keys P, f ∈ a.facts P k := by
  unfold ARule.derive ARule.facts
  split
  · simp only [ARule.keys, mem_ddS, List.mem_map, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, hf⟩
      exact ⟨_, ⟨r, hr, rfl⟩, r, ⟨hr, rfl⟩, hf⟩
    · rintro ⟨_, _, r, ⟨hr, _⟩, hf⟩
      exact ⟨r, hr, hf⟩
  · simp only [List.mem_filterMap, Option.mem_toList]

theorem rowFact?_place {a : ARule} {r : List String} {f : Fact} (h : a.rowFact? r = some f) :
    ∃ s, f = (a.head, a.place (r.take a.nkey) s) := by
  unfold ARule.rowFact? at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

theorem fact?_place {a : ARule} {P : List Fact} {k : List String} {f : Fact} (h : a.fact? P k = some f) :
    ∃ s, f = (a.head, a.place k s) := by
  unfold ARule.fact? at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

/-- Each of a key's facts is of the head and holds the key, with a value at its place. -/
theorem facts_place {a : ARule} {P : List Fact} {k : List String} {f : Fact} (h : f ∈ a.facts P k) :
    ∃ s, f = (a.head, a.place k s) := by
  unfold ARule.facts at h
  split at h
  · obtain ⟨r, hr, hf⟩ := List.mem_filterMap.mp h
    obtain ⟨-, hk⟩ := List.mem_filter.mp hr
    rw [decide_eq_true_eq] at hk
    exact hk ▸ rowFact?_place hf
  · exact fact?_place (Option.mem_toList.mp h)

/-- An aggregate as the levels see it: a rule deriving its head whose every leg is denied, so that its head stands
above each fact type it reads, as a denial's head does (Core.Strata), and a rule that reads its head stands with it or
above. It is never run: no leg of it binds the variable its consequent names. -/
def ARule.stand (a : ARule) : JRule :=
  { head := a.head, out := [.var 0], legs := a.jr.legs.map fun l => { l with neg := true } }

/-! ### The forms -/

/-- Insert's step for the distinct members: x before the accumulated list, unless the list holds it. -/
def keepF : Form := .cond (.prim "member") (.sel 2) (.prim "apndl")

/-- A list's members each once, at its last occurrence: the list with <> after it, folded by keepF. -/
def distF : Form := .comp (.insert keepF) (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [.q []]))))

/-- Whether a list is short enough for theta:dedup to answer: a length the mu can hold. -/
def shortF : Form := Compare.gtF (.const (.n (2 ^ 62))) (.prim "length")

/-- A list's members each once, at its last occurrence: theta:dedup, which sorts, and distF, which looks for each member
among those kept after it, for a list of 2^62 members or more alone. -/
def onceF : Form := .cond shortF (.prim "dedup") distF

/-- A row's first n values. -/
def keyF (n : Nat) : Form := listF ((List.range n).map fun i => .sel (i + 1))

/-- The rows of the aggregate's join, each once. -/
def aRowsF (a : ARule) : Form := .comp onceF (.comp (.alpha (.prim "tl")) (compileJR a.jr))

/-- From <key, rows>, the group's values: the value column of each row whose key it is. -/
def valsF (n : Nat) : Form :=
  .comp (.alpha (.comp (.sel (n + 1)) (.sel 2)))
    (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (keyF n) (.sel 2))))) (.prim "distl"))

/-- From <key, the fold's answer>, the head's values. -/
def placeF (a : ARule) : Form :=
  listF (((List.range (min a.pos a.nkey)).map fun i => .comp (.sel (i + 1)) (.sel 1)) ++
    .sel 2 :: (List.range (a.nkey - a.pos)).map fun i => .comp (.sel (a.pos + i + 1)) (.sel 1))

/-- From <key, rows>, the group's fact. -/
def factF (a : ARule) : Form :=
  .comp (.comp (.prim "apndl") (.pair (.const (.a a.head)) (placeF a))) (.pair (.sel 1) (.comp a.fold (valsF a.nkey)))

/-- A row as its key and itself: what theta:keyed keys the rows by. -/
def keyRowF (n : Nat) : Form := .pair (keyF n) (.prim "id")

/-- From <keys, rows>, each key with the rows keyed by their key: each row as its key and itself, sorted once by the
key's text (theta:keyed). -/
def keyedRowsF (n : Nat) : Form :=
  .comp (.prim "distr")
    (.pair (.sel 1) (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.comp (.alpha (keyRowF n)) (.sel 2)))))

/-- From <key, the keyed rows>, the group's values: the value column of each row its key finds by halving
(theta:at_key), the rows in their order. -/
def valsKF (n : Nat) : Form := .comp (.alpha (.comp (.sel (n + 1)) (.sel 2))) (.prim "theta:at_key")

/-- From <key, the keyed rows>, the group's fact. -/
def factKF (a : ARule) : Form :=
  .comp (.comp (.prim "apndl") (.pair (.const (.a a.head)) (placeF a))) (.pair (.sel 1) (.comp a.fold (valsKF a.nkey)))

/-- On <keys, rows>, whether the rows are fewer than theta:keyed numbers. -/
def fitsF : Form := Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2))

/-- A row's values past the key, which the function is applied to. -/
def inputsF (a : ARule) : Form := listF ((List.range (a.jr.out.length - a.nkey)).map fun i => .sel (a.nkey + i + 1))

/-- From a row, its fact in a list of its own, or an empty list where the function has no value for it. -/
def rowF (a : ARule) : Form :=
  .comp (.cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.q [])))) (.const (.q []))
      (listF [.comp (.prim "apndl") (.pair (.const (.a a.head)) (placeF a))]))
    (.pair (keyF a.nkey) (.comp a.fold (inputsF a)))

/-- A calculated value's rule as one form over a population: its rows each once, and each row's fact. -/
def calcF (a : ARule) : Form := .comp (.prim "concat") (.comp (.alpha (rowF a)) (aRowsF a))

/-- The aggregate as one form over a population: its rows each once, and their keys each once; then each group's
fact, its values found by its key among the rows keyed once by their key, a lookup by halving for each group
(keyedRowsF, valsKF), or, for 2^62 rows or more, among every row (factF), each group asking each row. -/
def groupsF (a : ARule) : Form :=
  .comp (.cond fitsF (.comp (.alpha (factKF a)) (keyedRowsF a.nkey)) (.comp (.alpha (factF a)) (.prim "distr")))
    (.comp (.pair (.comp onceF (.alpha (keyF a.nkey))) (.prim "id")) (aRowsF a))

/-- An aggregate's form: its groups' (groupsF), or for a calculated value its rows' (calcF). -/
def aggF (a : ARule) : Form := if a.op.single then calcF a else groupsF a

/-! ### The forms answer what the aggregate derives -/

theorem getD_lt (r : List String) {i : Nat} (h : i < r.length) : r.getD i "" = r[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem filterMap_get (n : Nat) : ∀ L : List (List String), (∀ r ∈ L, n < r.length) →
    L.filterMap (·[n]?) = L.map (·.getD n "")
  | [], _ => rfl
  | r :: L, h => by
    have hr := h r (by simp)
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hr, List.map_cons, getD_lt r hr,
      filterMap_get n L (fun r' hr' => h r' (by simp [hr']))]

theorem insO_cons (g : Obj → Option Obj) (x : Obj) : ∀ {l : List Obj}, l ≠ [] →
    insO g (x :: l) = (insO g l).bind fun acc => g (.q [x, acc])
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem beq_row (k t : List String) : Obj.beq (row k) (row t) = decide (k = t) := by
  have := any_beq_rows k [t]
  simpa using this

theorem evF_keepF {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y))
    (x : α) (L : List α) :
    evF keepF (.q [enc x, .q (L.map enc)]) = some (.q ((if x ∈ L then L else x :: L).map enc)) := by
  have hm : prim "member" (.q [enc x, .q (L.map enc)]) = some (tv (decide (x ∈ L))) := by
    rw [← any_beq_emb enc h]; simp [prim]
  rw [keepF, Compare.evF_cond_tv (b := decide (x ∈ L)) (by rw [evF_prim, hm])]
  by_cases hx : x ∈ L
  · simp [hx, evF_sel]
  · simp [hx, evF_prim, prim_apndl]

theorem ins_keep {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y)) :
    ∀ L : List α, insO (evF keepF) (L.map enc ++ [.q []]) = some (.q ((ddS L).map enc))
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.cons_append, insO_cons _ _ (by simp), ins_keep h xs, Option.bind_some, evF_keepF h]
    simp only [ddS, mem_ddS]

theorem evF_distF {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y))
    (L : List α) : evF distF (.q (L.map enc)) = some (.q ((ddS L).map enc)) := by
  rw [distF, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some, evF_const, Option.bind_some,
    Option.bind_some, evF_prim, prim_concat2, Option.bind_some]
  exact ins_keep h L

theorem evF_shortF (xs : List Obj) : evF shortF (.q xs) = some (tv (decide (xs.length < 2 ^ 62))) := by
  have hlen : prim "length" (.q xs) = some (.n xs.length) := rfl
  simp [shortF, Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, hlen, prim_gt_n]

/-- Each member once, whichever way the length sends it. -/
theorem evF_onceF {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y))
    (L : List α) : evF onceF (.q (L.map enc)) = some (.q ((ddS L).map enc)) := by
  rw [onceF, Compare.evF_cond_tv (evF_shortF _), evF_prim, prim_dedup, dedupL_emb h, evF_distF h]
  split <;> rfl

theorem derive_len {P : List Fact} {jr : JRule} {f : Fact} (h : f ∈ Join.derive P jr) :
    f.2.length = jr.out.length := by
  simp only [Join.derive, List.mem_filterMap] at h
  obtain ⟨e, _, he⟩ := h
  split at he
  · cases hm : jr.out.mapM (inst e) with
    | none => rw [hm] at he; cases he
    | some vs =>
      rw [hm] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact mapM_length hm
  · cases he

theorem rows_len {a : ARule} {P : List Fact} {r : List String} (h : r ∈ a.rows P) : r.length = a.jr.out.length := by
  simp only [ARule.rows, mem_ddS, List.mem_map] at h
  obtain ⟨f, hf, rfl⟩ := h
  exact derive_len hf

theorem evF_aRowsF (a : ARule) (P : List Fact) : evF (aRowsF a) (popObj P) = some (.q ((a.rows P).map row)) := by
  rw [aRowsF, evF_comp, evF_comp, compileJR_correct, Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some _ (fun f : Fact => row f.2) _ (fun f _ => by simp [Fact.obj, evF_prim, prim_tl, row])]
  simp only [Option.map_some, Option.bind_some]
  have := evF_onceF beq_row ((Join.derive P a.jr).map (·.2))
  simp only [List.map_map, Function.comp_def] at this
  rw [this]
  rfl

theorem range_take (r : List String) (m : Nat) (h : m ≤ r.length) :
    (List.range m).map (fun i => r.getD i "") = r.take m := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    simp at h1
    rw [getD_lt _ (by omega)]

theorem range_drop (r : List String) (m : Nat) :
    (List.range (r.length - m)).map (fun i => r.getD (m + i) "") = r.drop m := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    simp at h1
    rw [getD_lt _ (by omega)]

theorem sel_some (r : List String) (i : Nat) (h : i < r.length) :
    evF (.sel (i + 1)) (row r) = some (.a (r.getD i "")) := by
  rw [sel_row, List.getElem?_eq_getElem h, getD_lt r h]; rfl

theorem evF_keyF (n : Nat) (r : List String) (h : n ≤ r.length) : evF (keyF n) (row r) = some (row (r.take n)) := by
  rw [keyF, evF_listF, List.mapM_map, mapM_some _ (fun i => Obj.a (r.getD i "")) _ (fun i hi => by
    simp only [Function.comp_apply]
    exact sel_some r i (by simp at hi; omega))]
  simp only [Option.map_some, row, ← range_take r n h, List.map_map, Function.comp_def]

theorem evF_valsF (a : ARule) (P : List Fact) (hw : a.WF) (k : List String) :
    evF (valsF a.nkey) (.q [row k, .q ((a.rows P).map row)]) = some (.q ((a.vals P k).map .a)) := by
  have hl : ∀ r ∈ a.rows P, a.nkey < r.length := fun r hr => by rw [rows_len hr]; exact hw
  have htest : ∀ r ∈ a.rows P, evF (.comp (.prim "eq") (.pair (.sel 1) (.comp (keyF a.nkey) (.sel 2))))
      (.q [row k, row r]) = some (tv (decide (k = r.take a.nkey))) := by
    intro r hr
    rw [evF_comp, evF_pair, evF_sel, evF_comp, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some,
      evF_keyF a.nkey r (Nat.le_of_lt (hl r hr)), evF_prim, prim_eq, beq_row]
  rw [valsF, evF_comp, evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map]
  rw [evF_filter _ _ (by
    intro y hy
    simp only [List.mem_map, Function.comp_apply] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    rw [htest r hr]; rfl)]
  rw [Option.bind_some, evF_alpha, List.filter_map, List.mapM_map]
  simp only [Function.comp_def]
  have hf : ((a.rows P).filter fun r => holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.comp (keyF a.nkey)
      (.sel 2)))) (.q [row k, row r]))) = (a.rows P).filter fun r => decide (k = r.take a.nkey) := by
    apply List.filter_congr
    intro r hr
    simp only [htest r hr, holds_tv]
  rw [hf, mapM_some _ (fun r => Obj.a (r.getD a.nkey "")) _ (by
    intro r hr
    have hr' := (List.mem_filter.mp hr).1
    simp only [evF_comp, evF_sel, Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some]
    exact sel_some r a.nkey (hl r hr'))]
  simp only [Option.map_some, ARule.vals]
  rw [filterMap_get a.nkey _ (fun r hr => hl r (List.mem_filter.mp hr).1), List.map_map]
  rfl

theorem evF_placeF (a : ARule) (k : List String) (hk : k.length = a.nkey) (s : String) :
    evF (placeF a) (.q [row k, .a s]) = some (row (a.place k s)) := by
  have h1 : ∀ i, i < k.length → evF (.comp (.sel (i + 1)) (.sel 1)) (.q [row k, .a s]) = some (.a (k.getD i "")) := by
    intro i hi
    rw [evF_comp, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, Option.bind_some]
    exact sel_some k i hi
  rw [placeF, evF_listF, List.mapM_append, List.mapM_map,
    mapM_some _ (fun i => Obj.a (k.getD i "")) _ (fun i hi => by
      simp only [Function.comp_apply]; exact h1 i (by simp at hi; omega)),
    List.mapM_cons, List.mapM_map,
    mapM_some _ (fun i => Obj.a (k.getD (a.pos + i) "")) _ (fun i hi => by
      simp only [Function.comp_apply]
      have := h1 (a.pos + i) (by simp at hi; omega)
      rwa [show a.pos + i + 1 = (a.pos + i) + 1 from rfl])]
  have hA : (List.range (min a.pos a.nkey)).map (fun i => Obj.a (k.getD i "")) = (k.take a.pos).map Obj.a := by
    have := range_take k (min a.pos a.nkey) (by omega)
    rw [show k.take a.pos = k.take (min a.pos a.nkey) from List.take_eq_take_iff.mpr (by omega), ← this,
      List.map_map]
    rfl
  have hB : (List.range (a.nkey - a.pos)).map (fun i => Obj.a (k.getD (a.pos + i) "")) = (k.drop a.pos).map Obj.a := by
    have := range_drop k a.pos
    rw [hk] at this
    rw [← this, List.map_map]
    rfl
  have hs' : evF (.sel 2) (.q [Obj.q (k.map Obj.a), .a s]) = some (.a s) := rfl
  simp only [List.getD_eq_getElem?_getD] at hA hB
  simp [hs', hA, hB, ARule.place, row]

theorem keys_len {a : ARule} {P : List Fact} (hw : a.WF) {k : List String} (h : k ∈ a.keys P) :
    k.length = a.nkey := by
  simp only [ARule.keys, mem_ddS, List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  have := rows_len hr
  simp only [List.length_take]
  have hw' : a.nkey < a.jr.out.length := hw
  omega

theorem evF_factF (a : ARule) (P : List Fact) (hw : a.WF) (k : List String) (hk : k ∈ a.keys P) (f : Fact)
    (hf : a.fact? P k = some f) : evF (factF a) (.q [row k, .q ((a.rows P).map row)]) = some f.obj := by
  unfold ARule.fact? at hf
  split at hf
  · rename_i s hs
    simp only [Option.some.injEq] at hf
    subst hf
    rw [factF, evF_comp, evF_pair, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_comp, evF_valsF a P hw k, Option.bind_some, hs, Option.bind_some, Option.bind_some, evF_comp, evF_pair,
      evF_const, Option.bind_some, evF_placeF a k (keys_len hw hk) s, Option.bind_some, Option.bind_some, evF_prim]
    simp [row, prim, Fact.obj]
  · cases hf

theorem alpha_facts (a : ARule) (P : List Fact) (hw : a.WF)
    (ha : ((a.keys P).all fun k => (a.fact? P k).isSome) = true) :
    ((a.keys P).map fun k => Obj.q [row k, .q ((a.rows P).map row)]).mapM (evF (factF a)) =
      some (((a.keys P).filterMap (a.fact? P)).map Fact.obj) := by
  rw [List.all_eq_true] at ha
  have key : ∀ (K : List (List String)), (∀ k ∈ K, k ∈ a.keys P) →
      (K.map fun k => Obj.q [row k, .q ((a.rows P).map row)]).mapM (evF (factF a)) =
        some ((K.filterMap (a.fact? P)).map Fact.obj) := by
    intro K
    induction K with
    | nil => intro _; rfl
    | cons k K ih =>
      intro hK
      have hk := hK k (by simp)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (ha k hk)
      simp [List.mapM_cons, evF_factF a P hw k hk f hf, ih (fun k' hk' => hK k' (by simp [hk'])), hf]
  exact key _ (fun _ h => h)

/-- A row as its key and itself, as theta:keyed is given it. -/
def keyRow (n : Nat) (r : List String) : Obj := .q [row (r.take n), row r]

theorem evF_keyRowF (n : Nat) (r : List String) (h : n ≤ r.length) :
    evF (keyRowF n) (row r) = some (keyRow n r) := by
  rw [keyRowF, evF_pair, evF_keyF n r h, Option.bind_some, evF_prim, prim_id]
  rfl

/-- The keyed rows a key finds are the rows whose key it is, in their order. -/
theorem keyRow_filter (n : Nat) (L : List (List String)) (k : List String) :
    (L.map (keyRow n)).filter (fun e => Obj.beq (Keyed.headO e) (row k)) =
      (L.filter fun r => decide (k = r.take n)).map (keyRow n) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [Function.comp_apply, keyRow, Keyed.headO, beq_row]
  exact decide_eq_decide.mpr eq_comm

/-- From <key, the keyed rows>, where theta:at_key finds the rows whose key it is, the group's values, as valsF
answers them from every row. -/
theorem evF_valsKF (a : ARule) (P : List Fact) (hw : a.WF) (k : List String) (ix : Obj)
    (hix : atKeyP (.q [row k, ix]) =
      some (.q (((a.rows P).map (keyRow a.nkey)).filter fun e => Obj.beq (Keyed.headO e) (row k)))) :
    evF (valsKF a.nkey) (.q [row k, ix]) = some (.q ((a.vals P k).map .a)) := by
  have hl : ∀ r ∈ a.rows P, a.nkey < r.length := fun r hr => by rw [rows_len hr]; exact hw
  rw [valsKF, evF_comp, evF_prim, prim_atKey, hix, keyRow_filter, Option.bind_some, evF_alpha, mapM_map',
    mapM_some _ (fun r => Obj.a (r.getD a.nkey "")) _ (by
      intro r hr
      have hr' := (List.mem_filter.mp hr).1
      simp only [Function.comp_apply, keyRow, evF_comp, evF_sel, Nat.add_one_sub_one, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some]
      exact sel_some r a.nkey (hl r hr'))]
  simp only [Option.map_some, ARule.vals]
  rw [filterMap_get a.nkey _ (fun r hr => hl r (List.mem_filter.mp hr).1), List.map_map]
  rfl

theorem evF_factKF (a : ARule) (P : List Fact) (hw : a.WF) (k : List String) (hk : k ∈ a.keys P) (ix : Obj)
    (hix : atKeyP (.q [row k, ix]) =
      some (.q (((a.rows P).map (keyRow a.nkey)).filter fun e => Obj.beq (Keyed.headO e) (row k))))
    (f : Fact) (hf : a.fact? P k = some f) : evF (factKF a) (.q [row k, ix]) = some f.obj := by
  unfold ARule.fact? at hf
  split at hf
  · rename_i s hs
    simp only [Option.some.injEq] at hf
    subst hf
    rw [factKF, evF_comp, evF_pair, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_comp, evF_valsKF a P hw k ix hix, Option.bind_some, hs, Option.bind_some, Option.bind_some, evF_comp,
      evF_pair, evF_const, Option.bind_some, evF_placeF a k (keys_len hw hk) s, Option.bind_some, Option.bind_some,
      evF_prim]
    simp [row, prim, Fact.obj]
  · cases hf

theorem prim_keyedP (x : Obj) : prim "theta:keyed" x = keyedP x := by cases x <;> simp [prim]

/-- From <keys, rows>, fewer than theta:keyed numbers: the rows keyed once, and each key's fact from the rows it finds
among them. -/
theorem keyed_facts (a : ARule) (P : List Fact) (hw : a.WF)
    (ha : ((a.keys P).all fun k => (a.fact? P k).isSome) = true) (hn : (a.rows P).length < 2 ^ 62) :
    evF (.comp (.alpha (factKF a)) (keyedRowsF a.nkey)) (.q [.q ((a.keys P).map row), .q ((a.rows P).map row)]) =
      some (.q (((a.keys P).filterMap (a.fact? P)).map Fact.obj)) := by
  have hl : ∀ r ∈ a.rows P, a.nkey ≤ r.length := fun r hr => by
    rw [rows_len hr]; exact Nat.le_of_lt hw
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find ((a.rows P).map (keyRow a.nkey))
    (fun e he => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩) (by simpa using hn)
  have hent : evF (.alpha (keyRowF a.nkey)) (.q ((a.rows P).map row)) =
      some (.q ((a.rows P).map (keyRow a.nkey))) := by
    rw [evF_alpha, mapM_map', mapM_some _ (keyRow a.nkey) _ (fun r hr => by
      simp only [Function.comp_apply]; exact evF_keyRowF a.nkey r (hl r hr))]
    rfl
  have hrows : evF (keyedRowsF a.nkey) (.q [.q ((a.keys P).map row), .q ((a.rows P).map row)]) =
      some (.q ((a.keys P).map fun k => .q [row k, ix])) := by
    rw [keyedRowsF, evF_comp, evF_pair, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_comp, evF_pair, evF_const, Option.bind_some, evF_comp, evF_sel]
    simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    rw [hent, Option.bind_some, Option.bind_some, evF_prim, prim_keyedP, hix]
    simp only [Option.bind_some]
    rw [evF_prim, prim_distr, List.map_map]
    rfl
  rw [List.all_eq_true] at ha
  have key : ∀ K : List (List String), (∀ k ∈ K, k ∈ a.keys P) →
      (K.map fun k => Obj.q [row k, ix]).mapM (evF (factKF a)) = some ((K.filterMap (a.fact? P)).map Fact.obj) := by
    intro K
    induction K with
    | nil => intro _; rfl
    | cons k K ih =>
      intro hK
      have hk' := hK k (by simp)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (ha k hk')
      simp [List.mapM_cons, evF_factKF a P hw k hk' ix (hk (row k)).1 f hf,
        ih (fun k' hk'' => hK k' (by simp [hk''])), hf]
  rw [evF_comp, hrows, Option.bind_some, evF_alpha, key _ (fun _ h => h)]
  rfl

/-- The groups' form answers each group's fact, wherever the fold answers a text on every group. -/
theorem groupsF_correct (a : ARule) (P : List Fact) (hw : a.WF)
    (ha : ((a.keys P).all fun k => (a.fact? P k).isSome) = true) :
    evF (groupsF a) (popObj P) = some (.q (((a.keys P).filterMap (a.fact? P)).map Fact.obj)) := by
  have hl : ∀ r ∈ a.rows P, a.nkey ≤ r.length := fun r hr => by
    rw [rows_len hr]; exact Nat.le_of_lt hw
  have hkeys : evF (.alpha (keyF a.nkey)) (.q ((a.rows P).map row)) =
      some (.q (((a.rows P).map (·.take a.nkey)).map row)) := by
    rw [evF_alpha, List.mapM_map, mapM_some _ (fun r => row (r.take a.nkey)) _ (fun r hr => by
      simp only [Function.comp_apply]; exact evF_keyF a.nkey r (hl r hr))]
    simp [List.map_map, Function.comp_def]
  have hpair : evF (.comp (.pair (.comp onceF (.alpha (keyF a.nkey))) (.prim "id")) (aRowsF a)) (popObj P) =
      some (.q [.q ((a.keys P).map row), .q ((a.rows P).map row)]) := by
    rw [evF_comp, evF_aRowsF, Option.bind_some, evF_pair, evF_comp, hkeys, Option.bind_some, evF_onceF beq_row,
      Option.bind_some, evF_prim, prim_id, Option.bind_some]
    rfl
  have hlen : ∀ xs : List Obj, prim "length" (.q xs) = some (.n xs.length) := fun _ => rfl
  have hfit : evF fitsF (.q [.q ((a.keys P).map row), .q ((a.rows P).map row)]) =
      some (tv (decide ((a.rows P).length < 2 ^ 62))) := by
    simp [fitsF, Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, evF_sel, hlen, prim_gt_n]
  rw [groupsF, evF_comp, hpair, Option.bind_some, Compare.evF_cond_tv hfit]
  by_cases hn : (a.rows P).length < 2 ^ 62
  · simp only [decide_eq_true hn, ↓reduceIte]
    exact keyed_facts a P hw ha hn
  · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
    rw [evF_comp, evF_prim, prim_distr, Option.bind_some, evF_alpha]
    have h := alpha_facts a P hw ha
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [h]
    rfl

theorem evF_inputsF (a : ARule) (r : List String) (hr : r.length = a.jr.out.length) :
    evF (inputsF a) (row r) = some (row (r.drop a.nkey)) := by
  rw [inputsF, evF_listF, List.mapM_map, mapM_some _ (fun i => Obj.a (r.getD (a.nkey + i) "")) _ (fun i hi => by
    simp only [Function.comp_apply]
    exact sel_some r (a.nkey + i) (by simp at hi; omega))]
  simp only [Option.map_some, row, ← range_drop r a.nkey, hr, List.map_map, Function.comp_def]

/-- A row's form answers its fact, or no fact where the function has no value for it. -/
theorem evF_rowF (a : ARule) (P : List Fact) (hw : a.WF) {r : List String} (hr : r ∈ a.rows P)
    (ha : a.rowAnswers r = true) : evF (rowF a) (row r) = some (.q ((a.rowFact? r).toList.map Fact.obj)) := by
  have hl := rows_len hr
  have hw' : a.nkey < a.jr.out.length := hw
  have hk : (r.take a.nkey).length = a.nkey := by simp only [List.length_take]; omega
  unfold ARule.rowAnswers at ha
  rw [rowF, evF_comp, evF_pair, evF_keyF a.nkey r (by omega), Option.bind_some, evF_comp, evF_inputsF a r hl,
    Option.bind_some]
  split at ha
  · rename_i s hs
    have hf : a.rowFact? r = some (a.head, a.place (r.take a.nkey) s) := by unfold ARule.rowFact?; rw [hs]
    have hc : evF (.comp (.prim "eq") (.pair (.sel 2) (.const (.q [])))) (.q [row (r.take a.nkey), .a s]) =
        some (tv false) := by
      rw [evF_comp, evF_pair, evF_sel, evF_const]
      simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, evF_prim,
        prim_eq, Obj.beq]
    rw [hs, Option.bind_some, Option.bind_some, Compare.evF_cond_tv hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evF_listF, List.mapM_cons, evF_comp, evF_pair, evF_const, Option.bind_some, evF_placeF a _ hk s,
      Option.bind_some, Option.bind_some, evF_prim, hf]
    simp [row, prim, Fact.obj]
  · rename_i hs
    have hf : a.rowFact? r = none := by unfold ARule.rowFact?; rw [hs]
    have hc : evF (.comp (.prim "eq") (.pair (.sel 2) (.const (.q [])))) (.q [row (r.take a.nkey), .q []]) =
        some (tv true) := by
      rw [evF_comp, evF_pair, evF_sel, evF_const]
      simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, evF_prim,
        prim_eq, Obj.beq, Obj.beq.beqList]
    rw [hs, Option.bind_some, Option.bind_some, Compare.evF_cond_tv hc, hf]
    rfl
  · cases ha

/-- A calculated value's fact in a row: where its function is the form of the row's steps, it holds the row's key and
the value the steps give, and the row has none where they give none. -/
theorem calc_row {a : ARule} {f : String} {ss : List Fn.Step} {k : Fn.In} (ho : a.op = .calc f)
    (hf : Fn.formOf f = Fn.calcF ss k) (hw : a.WF) {r : List String} (hr : r.length = a.jr.out.length)
    {o : Option String} (h : Fn.answer ss k (r.drop a.nkey) = some o) :
    a.rowFact? r = o.map fun s => (a.head, a.place (r.take a.nkey) s) := by
  have hw' : a.nkey < a.jr.out.length := hw
  have hn : r.drop a.nkey ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_drop, List.length_nil] at this
    omega
  have he := Fn.evF_calcF hn h
  have hfold : a.fold = Fn.calcF ss k := by unfold ARule.fold; rw [ho]; exact hf
  unfold ARule.rowFact?
  rw [hfold, he]
  cases o <;> rfl

/-- A calculated value's form answers each row's fact, wherever the function answers for every row. -/
theorem calcF_correct (a : ARule) (P : List Fact) (hw : a.WF) (ha : (a.rows P).all a.rowAnswers = true) :
    evF (calcF a) (popObj P) = some (.q (((a.rows P).filterMap a.rowFact?).map Fact.obj)) := by
  rw [List.all_eq_true] at ha
  rw [calcF, evF_comp, evF_comp, evF_aRowsF, Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some _ (fun r => Obj.q ((a.rowFact? r).toList.map Fact.obj)) _ (fun r hr => by
      simp only [Function.comp_apply]; exact evF_rowF a P hw hr (ha r hr)),
    Option.map_some, Option.bind_some, evF_prim,
    show (a.rows P).map (fun r => Obj.q ((a.rowFact? r).toList.map Fact.obj)) =
      ((a.rows P).map fun r => (a.rowFact? r).toList.map Fact.obj).map Obj.q by rw [List.map_map]; rfl,
    prim_concat]
  congr 2
  induction a.rows P with
  | nil => rfl
  | cons r L ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.filterMap_cons]
    cases a.rowFact? r <;> rfl

/-- The aggregate's form answers what it derives, wherever its fold answers a text on every group, and a calculated
value's function answers for every row. -/
theorem aggF_correct (a : ARule) (P : List Fact) (hw : a.WF) (ha : a.answers P = true) :
    evF (aggF a) (popObj P) = some (.q ((a.derive P).map Fact.obj)) := by
  unfold aggF ARule.derive
  unfold ARule.answers at ha
  split
  · rename_i h
    rw [if_pos h] at ha
    exact calcF_correct a P hw ha
  · rename_i h
    rw [if_neg h] at ha
    exact groupsF_correct a P hw ha

/-- An aggregate derives by its join's rows alone. -/
theorem derive_congr {a : ARule} {P Q : List Fact} (h : Join.derive P a.jr = Join.derive Q a.jr) :
    a.derive P = a.derive Q := by
  have hr : a.rows P = a.rows Q := by simp only [ARule.rows, h]
  have hf : a.fact? P = a.fact? Q := by
    funext k
    simp only [ARule.fact?, ARule.vals, hr]
  simp only [ARule.derive, ARule.keys, hr, hf]

/-- Each fact an aggregate derives is of its head. -/
theorem derive_head {a : ARule} {P : List Fact} {f : Fact} (hf : f ∈ a.derive P) : f.1 = a.head := by
  obtain ⟨_, _, h⟩ := mem_derive.mp hf
  obtain ⟨_, rfl⟩ := facts_place h
  rfl

/-- Each fact an aggregate derives is of its head, and holds the key's values and the fold's answer. -/
theorem derive_arity (a : ARule) (P : List Fact) (hw : a.WF) :
    ∀ f ∈ a.derive P, f.1 = a.head ∧ f.2.length = a.nkey + 1 := by
  intro f hf
  obtain ⟨k, hk, hf⟩ := mem_derive.mp hf
  obtain ⟨s, rfl⟩ := facts_place hf
  refine ⟨rfl, ?_⟩
  have := keys_len hw hk
  simp only [ARule.place, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-! ### A fold over any order

A count answers the number of its group's values, whatever their order (sym_count), and a greatest or a least the one of
them that none is above or below (sym_max, sym_min). A sum folds them by lambda's
addition, which keeps fourteen significant digits of each partial sum (lambda's dec:add), so where a partial sum has
more, the order a group's values come in can change its answer; no theorem of the core says what value:add answers
(Core.Tables), so that a sum answers the same over any order is the mu's word, as ARule.Sym states it. Where a fold
answers the same over any order of its values, the aggregate derives the same facts, as a set, over populations its join
finds the same rows in (derive_sym): what it derives is a function of the facts as a set, as Definition 3 reads a
population. -/

/-- A fold that answers the same over any order of a group's values. A calculated value's function takes the values of
one row, each at its own place, so no order of a group's enters it. -/
def ARule.Sym (a : ARule) : Prop :=
  a.op.single = false →
    ∀ xs ys : List String, xs.Perm ys → evF a.fold (.q (xs.map .a)) = evF a.fold (.q (ys.map .a))

/-- A count answers the same over any order of its group's values: their number. -/
theorem sym_count {a : ARule} (h : a.op = .count) : a.Sym := by
  intro _ xs ys hp
  simp only [ARule.fold, h, AggOp.fold, countF, evF, prim_length, List.length_map, hp.length_eq]

/-- A greatest answers the same over any order of its group's values: the one that none is above. -/
theorem sym_max {a : ARule} (h : a.op = .max) : a.Sym := by
  intro _ xs ys hp
  simp only [ARule.fold, h, AggOp.fold, Compare.evF_maxF]
  rw [Compare.extreme_perm (o := .gt) (by decide) hp]

/-- A least answers the same over any order of its group's values: the one that none is below. -/
theorem sym_min {a : ARule} (h : a.op = .min) : a.Sym := by
  intro _ xs ys hp
  simp only [ARule.fold, h, AggOp.fold, Compare.evF_minF]
  rw [Compare.extreme_perm (o := .lt) (by decide) hp]

/-- The fact a greatest or a least derives for a group holds the one of the group's values that none is above, or none
below, in the order of all values (Compare.rank). -/
theorem fact?_extreme {a : ARule} {o : Ordering} (h : (a.op = .max ∧ o = .gt) ∨ (a.op = .min ∧ o = .lt))
    {P : List Fact} {k : List String} {f : Fact} :
    a.fact? P k = some f ↔ ∃ m ∈ a.vals P k, (∀ y ∈ a.vals P k, Compare.rank y m ≠ o) ∧ f = (a.head, a.place k m) := by
  have ho : o ≠ .eq := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have he : evF a.fold (.q ((a.vals P k).map .a)) = (Compare.extreme o (a.vals P k)).map .a := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simp only [ARule.fold, h, AggOp.fold, Compare.evF_maxF]
    · simp only [ARule.fold, h, AggOp.fold, Compare.evF_minF]
  unfold ARule.fact?
  rw [he]
  cases hx : Compare.extreme o (a.vals P k) with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
    intro m hm hle _
    rw [(Compare.extreme_iff ho).mpr ⟨hm, hle⟩] at hx
    cases hx
  | some m =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨m, ((Compare.extreme_iff ho).mp hx).1, ((Compare.extreme_iff ho).mp hx).2, rfl⟩
    · rintro ⟨n, hn, hle, rfl⟩
      rw [(Compare.extreme_iff ho).mpr ⟨hn, hle⟩] at hx
      rw [Option.some.inj hx]

/-- A calculated value answers the same over any order, whatever its function. -/
theorem sym_calc {a : ARule} (h : a.op.single = true) : a.Sym := fun h' => absurd (h.symm.trans h') (by decide)

/-- Where its fold answers the same over any order, an aggregate derives the same facts, as a set, over populations its
join finds the same rows in. -/
theorem derive_sym {a : ARule} (hs : a.Sym) {P Q : List Fact}
    (h : ∀ f, f ∈ Join.derive P a.jr ↔ f ∈ Join.derive Q a.jr) : ∀ f, f ∈ a.derive P ↔ f ∈ a.derive Q := by
  have hr : (a.rows P).Perm (a.rows Q) := by
    refine (List.perm_ext_iff_of_nodup (nodup_ddS _) (nodup_ddS _)).mpr fun r => ?_
    simp only [mem_ddS, List.mem_map]
    exact ⟨fun ⟨f, hf, he⟩ => ⟨f, (h f).mp hf, he⟩, fun ⟨f, hf, he⟩ => ⟨f, (h f).mpr hf, he⟩⟩
  intro f
  unfold ARule.derive
  split
  · simp only [List.mem_filterMap, hr.mem_iff]
  · rename_i hn
    have hk : ∀ k, k ∈ a.keys P ↔ k ∈ a.keys Q := fun k => by
      simp only [ARule.keys, mem_ddS, List.mem_map]
      exact ⟨fun ⟨r, hr', he⟩ => ⟨r, hr.mem_iff.mp hr', he⟩, fun ⟨r, hr', he⟩ => ⟨r, hr.mem_iff.mpr hr', he⟩⟩
    have hf : ∀ k, a.fact? P k = a.fact? Q k := fun k => by
      have hv : (a.vals P k).Perm (a.vals Q k) := by
        unfold ARule.vals
        exact (hr.filter _).filterMap _
      unfold ARule.fact?
      rw [hs (by simpa using hn) _ _ hv]
    simp only [List.mem_filterMap, hf, hk]

end Core.Agg
