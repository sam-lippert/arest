import LambdaHost.Core.Ask
import LambdaHost.Core.Extreme
import LambdaHost.Core.ReachRun
import LambdaHost.Core.StoreReads
/-
WHAT A QUERY ANSWERS. docs/09-mcp-verbs.md gives each form of a query its rows ("those whose column equals the value",
"G's column 2 matched with H's column 1"), and AREST.tex takes the retrieval operators to be Codd's theta-1: projection,
natural join, tie and restriction. Query is that language, and Query.rows its meaning, each form an operation on the
lists of rows its sources have: a filter, a map, a product. It answers nothing where a row lacks a column the query
names, where a compared value is no text, and where a population has 2^62 rows or more.

queryF_answers: for a query nested at most twelve deep over fact types the store has statements of, app:query answers
exactly those rows, each once, under the mu and over every table that extends lambda/base's definitions. It asks the
store for the fact types the query names and no others, each once.
-/
namespace Core.Ask
open Mu Algebra Reach

abbrev Row := List Obj

/-- Rows as the object a form reads. -/
def rowsO (rs : List Row) : Obj := .q (rs.map .q)

instance : DecidableEq Obj := fun a b => decidable_of_iff (Obj.beq a b = true) (DS.beq_iff a b)

theorem beq_dec (a b : Obj) : Obj.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq]

theorem beq_rows (a b : Row) : Obj.beq (.q a) (.q b) = decide (a = b) := by
  rw [beq_dec]
  exact decide_eq_decide.mpr ⟨fun h => by injection h, fun h => h ▸ rfl⟩

/-! ## The language -/

/-- A column as a client names it: a number counted from 1, or its numeral. -/
structure Col where
  /-- the column, counted from 0 -/
  i : Nat
  /-- whether it is written as text -/
  text : Bool

def Col.obj (c : Col) : Obj := if c.text then .a (toString (c.i + 1)) else .n (c.i + 1)

/-- A row's value at a column. -/
def Col.of (c : Col) (r : Row) : Option Obj := r[c.i]?

/-- The least and the greatest, the sum and the average. -/
inductive Fold | sum | avg | min | max

/-- A query: a fact type's name, or a form over queries. -/
inductive Query
  | name (k : String)
  | sel (s : Query) (c : Col) (v : Obj)
  | starts (s : Query) (c : Col) (t : String)
  | contains (s : Query) (c : Col) (t : String)
  | cmp (s : Query) (i j : Col)
  | startscol (s : Query) (i j : Col)
  | containscol (s : Query) (i j : Col)
  | proj (s : Query) (cs : List Col)
  | pairwith (s : Query) (v : Obj)
  | flat (s : Query)
  | join (g h : Query) (cs : Option (List Col))
  | joinon (l r : Query) (on : List (Col × Col)) (cs : Option (List Col))
  | minus (l r : Query)
  | union (l r : Query)
  | count (s : Query) (c : Col)
  | fold (f : Fold) (s : Query) (c o : Col)

def colsO (cs : List Col) : Obj := .q (cs.map Col.obj)

def Fold.name : Fold → String
  | .sum => "sum"
  | .avg => "avg"
  | .min => "min"
  | .max => "max"

/-- A query as a client writes it. -/
def Query.obj : Query → Obj
  | .name k => .a k
  | .sel s c v => .q [.a "sel", s.obj, c.obj, v]
  | .starts s c t => .q [.a "starts", s.obj, c.obj, .a t]
  | .contains s c t => .q [.a "contains", s.obj, c.obj, .a t]
  | .cmp s i j => .q [.a "cmp", s.obj, i.obj, j.obj]
  | .startscol s i j => .q [.a "startscol", s.obj, i.obj, j.obj]
  | .containscol s i j => .q [.a "containscol", s.obj, i.obj, j.obj]
  | .proj s cs => .q [.a "proj", s.obj, colsO cs]
  | .pairwith s v => .q [.a "pairwith", s.obj, v]
  | .flat s => .q [.a "flat", s.obj]
  | .join g h cs => .q (.a "join" :: g.obj :: h.obj :: cs.toList.map colsO)
  | .joinon l r on cs => .q (.a "joinon" :: l.obj :: r.obj :: .q (on.map fun p => .q [p.1.obj, p.2.obj]) ::
      cs.toList.map colsO)
  | .minus l r => .q [.a "minus", l.obj, r.obj]
  | .union l r => .q [.a "union", l.obj, r.obj]
  | .count s c => .q [.a "count", s.obj, c.obj]
  | .fold f s c o => .q [.a f.name, s.obj, c.obj, o.obj]

/-- How deep a query nests. -/
def Query.depth : Query → Nat
  | .name _ => 0
  | .sel s _ _ | .starts s _ _ | .contains s _ _ | .cmp s _ _ | .startscol s _ _ | .containscol s _ _ | .proj s _
  | .pairwith s _ | .flat s | .count s _ | .fold _ s _ _ => s.depth + 1
  | .join l r _ | .joinon l r _ _ | .minus l r | .union l r => max l.depth r.depth + 1

/-- The fact types a query names. -/
def Query.names : Query → List String
  | .name k => [k]
  | .sel s _ _ | .starts s _ _ | .contains s _ _ | .cmp s _ _ | .startscol s _ _ | .containscol s _ _ | .proj s _
  | .pairwith s _ | .flat s | .count s _ | .fold _ s _ _ => s.names
  | .join l r _ | .joinon l r _ _ | .minus l r | .union l r => l.names ++ r.names

/-! ## Its meaning -/

/-- Rows where they are fewer than 2^62 and a condition holds; else nothing. -/
def given (b : Bool) (rs : List Row) : Option (List Row) := if b && decide (rs.length < 2 ^ 62) then some rs else none

/-- Whether every row has the column, one of the first sixteen. -/
def Col.on (c : Col) (rs : List Row) : Bool := decide (c.i < K) && rs.all fun r => (c.of r).isSome

/-- Whether every row has a text at the column. -/
def Col.texts (c : Col) (rs : List Row) : Bool := decide (c.i < K) && rs.all fun r => match c.of r with
  | some (.a _) => true
  | _ => false

/-- A row's value at a column it has, and its text. -/
def Col.val (c : Col) (r : Row) : Obj := (c.of r).getD (.a "")
def Col.str (c : Col) (r : Row) : String := match c.of r with
  | some (.a s) => s
  | _ => ""

/-- Whether a text starts with one that is not empty, and whether it contains it. -/
def startsWith (v t : String) : Bool := decide (t ≠ "" ∧ t.toList <+: v.toList)
def within (v t : String) : Bool := decide (t ≠ "" ∧ t.toList <:+: v.toList)

/-- The length below which a text is sought in another. -/
def short (t : String) : Bool := decide (t.toList.length < 2 ^ 20)

/-- A row's values at some columns. -/
def pick (cs : List Col) (r : Row) : Row := cs.map (·.val r)

/-- Rows projected on the columns a join names, where it names some. -/
def onto (cs : Option (List Col)) (rs : List Row) : Option (List Row) := match cs with
  | none => some rs
  | some cs => (given (cs.all (·.on rs)) (rs.map (pick cs))).map ddS

/-- A row with its first value, a list, spliced into its members. -/
def spliced : Row → Option Row
  | .q ys :: r => some (ys ++ r)
  | _ => none

/-- Each row of G with each of H whose first value is its second: G's values, then H's after its first. -/
def joined (gs hs : List Row) : List Row :=
  gs.flatMap fun g => (hs.filter fun h => decide (h.head? = g[1]?)).map (g ++ ·.tail)

/-- Whether two rows agree on every pair of columns. -/
def agree (on : List (Col × Col)) (l r : Row) : Bool := on.all fun p => decide (p.1.val l = p.2.val r)

/-- Each row of L with each of R that agrees with it: L's values, then R's. -/
def matched (on : List (Col × Col)) (ls rs : List Row) : List Row :=
  ls.flatMap fun l => (rs.filter (agree on l)).map (l ++ ·)

/-- The rows with a value at a column. -/
def group (c : Col) (rs : List Row) (v : Obj) : List Row := rs.filter fun r => decide (c.val r = v)

def Fold.form : Fold → Form
  | .sum => Agg.sumF
  | .avg => Agg.avgF
  | .min => Compare.minF
  | .max => Compare.maxF

/-- What a query answers, over the rows t gives each fact type. -/
def Query.rows (t : String → Option (List Row)) : Query → Option (List Row)
  | .name k => t k
  | .sel s c v => do let rs ← s.rows t; given (c.on rs) (rs.filter fun r => decide (c.val r = v))
  | .starts s c p => do let rs ← s.rows t; given (c.texts rs && short p) (rs.filter fun r => startsWith (c.str r) p)
  | .contains s c p => do let rs ← s.rows t; given (c.texts rs && short p) (rs.filter fun r => within (c.str r) p)
  | .cmp s i j => do
    let rs ← s.rows t
    given (i.texts rs && j.texts rs) (rs.filter fun r => Join.holds .lt (i.str r) (j.str r))
  | .startscol s i j => do
    let rs ← s.rows t
    given (i.texts rs && j.texts rs && rs.all fun r => short (j.str r))
      (rs.filter fun r => startsWith (i.str r) (j.str r))
  | .containscol s i j => do
    let rs ← s.rows t
    given (i.texts rs && j.texts rs && rs.all fun r => short (j.str r))
      (rs.filter fun r => within (i.str r) (j.str r))
  | .proj s cs => do let rs ← s.rows t; onto (some cs) rs
  | .pairwith s v => do let rs ← s.rows t; (given true (rs.map (· ++ [v]))).map ddS
  | .flat s => do
    let rs ← s.rows t
    let out ← rs.mapM spliced
    (given true out).map ddS
  | .join g h cs => do
    let gs ← g.rows t
    let hs ← h.rows t
    let out ← given (gs.all (fun g => decide (1 < g.length)) && hs.all (fun h => !h.isEmpty) &&
        decide (hs.length < 2 ^ 62)) (joined gs hs)
    onto cs (ddS out)
  | .joinon l r on cs => do
    let ls ← l.rows t
    let rs ← r.rows t
    let out ← given (on.all (fun p => p.1.on ls && p.2.on rs) && decide (rs.length < 2 ^ 62)) (matched on ls rs)
    onto cs (ddS out)
  | .minus l r => do
    let ls ← l.rows t
    let rs ← r.rows t
    given (ls.all (fun l => !l.isEmpty) && rs.all (fun r => !r.isEmpty) && decide (rs.length < 2 ^ 62))
      (ls.filter fun l => !decide (l ∈ rs))
  | .union l r => do
    let ls ← l.rows t
    let rs ← r.rows t
    given (ls.all (fun l => !l.isEmpty) && rs.all (fun r => !r.isEmpty) && decide (ls.length < 2 ^ 62))
      (ls ++ rs.filter fun r => !decide (r ∈ ls))
  | .count s c => do
    let rs ← s.rows t
    if c.on rs && decide (rs.length < 2 ^ 62) then
      some ((ddS (rs.map c.val)).map fun v => [v, .a (toString (group c rs v).length)])
    else none
  | .fold f s c o => do
    let rs ← s.rows t
    if c.on rs && o.on rs && decide (rs.length < 2 ^ 62) then
      (ddS (rs.map c.val)).mapM fun v => (evF f.form (.q ((group c rs v).map o.val))).map fun x => [v, x]
    else none

/-! ## A test on two values -/

/-- A form that tests whether P holds of what it reads. -/
def Tests (p : Form) (x : Obj) (P : Prop) : Prop := ∃ b, evF p x = some (tv b) ∧ (b = true ↔ P)

theorem Tests.is {p : Form} {x : Obj} {P : Prop} [Decidable P] (h : Tests p x P) : evF p x = some (tv (decide P)) := by
  obtain ⟨b, hb, hp⟩ := h
  rw [hb]
  congr 2
  rw [Bool.eq_iff_iff, hp, decide_eq_true_eq]

theorem prim_member (x : Obj) (ys : List Obj) : prim "member" (.q [x, .q ys]) = some (tv (ys.any (Obj.beq x))) := by
  simp [prim]

theorem prim_length (xs : List Obj) : prim "length" (.q xs) = some (.n xs.length) := by simp [prim]

/-! ### A column of a row -/

theorem str_inj {a b : Nat} : (toString a == toString b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    have := congrArg String.toList h
    rwa [show toString a = Nat.repr a from rfl, show toString b = Nat.repr b from rfl, Nat.toList_repr,
      Nat.toList_repr] at this
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h'
  simpa only [Nat.ofDigitChars_toDigits (by decide : 1 < 10) (Nat.le_refl 10)] using this

theorem col_test (c : Col) (k : Nat) (r : Row) :
    evF (.comp (.prim "member") (.pair (.sel 1) (.const (.q [.n (k + 1), .a (toString (k + 1))])))) (.q [c.obj, .q r]) =
      some (tv (decide (c.i = k))) := by
  show prim "member" (.q [c.obj, .q [.n (k + 1), .a (toString (k + 1))]]) = _
  rw [prim_member, Col.obj]
  cases c.text with
  | true =>
    show some (tv (false || (toString (c.i + 1) == toString (k + 1) || false))) = _
    rw [str_inj]; simp
  | false =>
    show some (tv ((c.i + 1 == k + 1) || (false || false))) = _
    have same : (c.i + 1 == k + 1) = decide (c.i = k) := by rw [Bool.eq_iff_iff]; simp
    rw [same, Bool.or_false, Bool.or_false]

theorem colF_at (c : Col) (r : Row) : ∀ k, c.i < k → evF (colF k) (.q [c.obj, .q r]) = c.of r
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    rw [colF, Compare.evF_cond_tv (col_test c k r)]
    by_cases he : c.i = k
    · simp only [he, decide_true, if_true]
      show evF (.sel (k + 1)) (.q r) = _
      rw [evF_sel, Col.of, he, Nat.add_sub_cancel]
    · simp only [he, decide_false, Bool.false_eq_true, if_false]
      exact colF_at c r k (by omega)

theorem colF_noDedup : ∀ k, (colF k).usesDedup = false
  | 0 => rfl
  | k + 1 => by simp [colF, Form.usesDedup, colF_noDedup k]

theorem on_of {c : Col} {rs : List Row} (h : c.on rs = true) : c.i < K ∧ ∀ r ∈ rs, c.of r = some (c.val r) := by
  simp only [Col.on, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.2 r hr)
  rw [Col.val, hv]; rfl

theorem texts_of {c : Col} {rs : List Row} (h : c.texts rs = true) :
    c.i < K ∧ ∀ r ∈ rs, c.of r = some (.a (c.str r)) := by
  simp only [Col.texts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := h.2 r hr
  rw [Col.str]
  split at this
  · rename_i s hs; rw [hs]
  · cases this

/-! ### The rows a test keeps -/

theorem kept {t : Form} {a : Obj} {rs : List Row} {test : Row → Bool}
    (h : ∀ r ∈ rs, evF t (.q [a, .q r]) = some (tv (test r))) :
    evF (.comp (.alpha (.sel 2)) (.comp (.filter t) (.prim "distl"))) (.q [a, rowsO rs]) =
      some (rowsO (rs.filter test)) := by
  rw [evF_comp, evF_comp, rowsO, evF_prim, prim_distl, Option.bind_some, List.map_map,
    evF_filter _ _ (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      show (evF t (.q [a, .q r])).isSome = true
      rw [h r hr]; rfl), Option.bind_some, List.filter_map, evF_alpha,
    mapM_map_some (evF (.sel 2)) _ Obj.q _ (fun _ _ => rfl)]
  refine congrArg (fun l => some (Obj.q (l.map Obj.q))) (List.filter_congr fun r hr => ?_)
  show holds (evF t (.q [a, .q r])) = _
  rw [h r hr, holds_tv]

theorem evF_withValF {p : Form} {c : Col} (hc : c.i < K) {v : Obj} {rs : List Row} {test : Row → Bool}
    (h : ∀ r ∈ rs, ∃ w, c.of r = some w ∧ evF p (.q [w, v]) = some (tv (test r))) :
    evF (withValF p) (.q [.q [c.obj, v], rowsO rs]) = some (rowsO (rs.filter test)) :=
  kept fun r hr => by
    obtain ⟨w, hw, hp⟩ := h r hr
    have h1 : evF (.comp (colF K) firstOf) (.q [.q [c.obj, v], .q r]) = some w := by
      rw [evF_comp, show evF firstOf (.q [.q [c.obj, v], .q r]) = some (.q [c.obj, .q r]) from rfl, Option.bind_some,
        colF_at c r K hc, hw]
    rw [evF_comp, evF_pair, h1, show evF (.comp (.sel 2) (.sel 1)) (.q [.q [c.obj, v], .q r]) = some v from rfl]
    exact hp

theorem evF_withColF {p : Form} {i j : Col} (hi : i.i < K) (hj : j.i < K) {rs : List Row} {test : Row → Bool}
    (h : ∀ r ∈ rs, ∃ a b, i.of r = some a ∧ j.of r = some b ∧ evF p (.q [a, b]) = some (tv (test r))) :
    evF (withColF p) (.q [.q [i.obj, j.obj], rowsO rs]) = some (rowsO (rs.filter test)) :=
  kept fun r hr => by
    obtain ⟨a, b, ha, hb, hp⟩ := h r hr
    have h1 : evF (.comp (colF K) firstOf) (.q [.q [i.obj, j.obj], .q r]) = some a := by
      rw [evF_comp, show evF firstOf (.q [.q [i.obj, j.obj], .q r]) = some (.q [i.obj, .q r]) from rfl,
        Option.bind_some, colF_at i r K hi, ha]
    have h2 : evF (.comp (colF K) secondOf) (.q [.q [i.obj, j.obj], .q r]) = some b := by
      rw [evF_comp, show evF secondOf (.q [.q [i.obj, j.obj], .q r]) = some (.q [j.obj, .q r]) from rfl,
        Option.bind_some, colF_at j r K hj, hb]
    rw [evF_comp, evF_pair, h1, h2]
    exact hp

/-! ### Whether a list starts with another -/

theorem evF_tls : ∀ (p : Nat) (xs : List Obj), p ≤ xs.length →
    evF (.iter p (.prim "tl")) (.q xs) = some (.q (xs.drop p))
  | 0, xs, _ => by rw [evF_iter0, List.drop_zero]
  | p + 1, [], h => absurd h (by simp)
  | p + 1, x :: xs, h => by
    rw [iter_succ', evF_prim, prim_tl, Option.bind_some, evF_tls p xs (by simpa using h), List.drop_succ_cons]

/-- What dropStepF keeps: how many to drop, how many are, and what is left. -/
def dropS (k c : Nat) (xs : List Obj) : Obj := .q [.q [.n k, .n c], .q xs]

theorem evF_dropStep {p k c : Nat} {xs : List Obj} (hk : k < 2 ^ 62) (hp : p < 2 ^ 62) (hc : c ≤ k)
    (hl : k - c ≤ xs.length) : evF (dropStepF p) (dropS k c xs) =
      some (if k < c + p then dropS k c xs else dropS k (c + p) (xs.drop p)) := by
  have h1 : evF (.comp (.prim "+") (.pair (.comp (.sel 2) (.sel 1)) (.const (.n p)))) (dropS k c xs) =
      some (.n (c + p)) := by
    show prim "+" (.q [.n c, .n p]) = _
    exact prim_plus _ _ (by omega)
  have h2 : evF (.comp (.sel 1) (.sel 1)) (dropS k c xs) = some (.n k) := rfl
  have ht : evF (.comp (.prim "gt") (.pair (.comp (.prim "+") (.pair (.comp (.sel 2) (.sel 1)) (.const (.n p))))
      (.comp (.sel 1) (.sel 1)))) (dropS k c xs) = some (tv (decide (k < c + p))) := by
    rw [evF_comp, evF_pair, h1, h2]
    exact prim_gt_n _ _
  rw [dropStepF, Compare.evF_cond_tv ht]
  by_cases h : k < c + p
  · simp only [h, decide_true, if_true]
    exact prim_id _
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [evF_pair, evF_pair, h1, h2, evF_comp, show evF (.sel 2) (dropS k c xs) = some (.q xs) from rfl]
    simp only [Option.bind_some]
    rw [evF_tls p xs (by omega)]
    rfl

/-- The steps of the powers of two below 2^b, the greatest first. -/
def stepsF : Nat → Form
  | 0 => .prim "id"
  | b + 1 => .comp (stepsF b) (dropStepF (2 ^ b))

theorem stepsF_eq : ∀ b, ((List.range b).map (2 ^ ·)).foldl (fun f p => .comp f (dropStepF p)) (.prim "id") = stepsF b
  | 0 => rfl
  | b + 1 => by rw [List.range_succ, List.map_append, List.foldl_append, stepsF_eq b]; rfl

theorem evF_stepsF {k : Nat} (hk : k < 2 ^ 62) : ∀ (b : Nat), b ≤ 61 → ∀ (c : Nat) (xs : List Obj), c ≤ k →
    k - c ≤ xs.length → k - c < 2 ^ b → evF (stepsF b) (dropS k c xs) = some (dropS k k (xs.drop (k - c)))
  | 0, _, c, xs, hc, _, h => by
    obtain rfl : c = k := by simp at h; omega
    rw [stepsF, evF_prim, prim_id, Nat.sub_self, List.drop_zero]
  | b + 1, hb, c, xs, hc, hl, h => by
    have hp : 2 ^ b < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h
    rw [stepsF, evF_comp, evF_dropStep hk hp hc hl, Option.bind_some]
    split
    · rename_i hs
      exact evF_stepsF hk b (by omega) c xs hc hl (by omega)
    · rename_i hs
      rw [evF_stepsF hk b (by omega) (c + 2 ^ b) (xs.drop (2 ^ b)) (by omega) (by rw [List.length_drop]; omega)
        (by omega), List.drop_drop]
      congr 3
      omega

theorem evF_dropBits {b k : Nat} {xs : List Obj} (hb : b ≤ 61) (h : k < 2 ^ b) (hl : k ≤ xs.length) :
    evF (dropBitsF b) (.q [.n k, .q xs]) = some (.q (xs.drop k)) := by
  have hk : k < 2 ^ 62 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  rw [dropBitsF, stepsF_eq, evF_comp, evF_comp,
    show evF (.pair (.pair (.sel 1) (.const (.n 0))) (.sel 2)) (.q [.n k, .q xs]) = some (dropS k 0 xs) from rfl,
    Option.bind_some, evF_stepsF hk b hb 0 xs (Nat.zero_le _) (by simpa using hl) (by simpa using h), Option.bind_some,
    Nat.sub_zero]
  rfl

theorem evF_dropF {k : Nat} {xs : List Obj} (h : k < 2 ^ 20) (hl : k ≤ xs.length) :
    evF dropF (.q [.n k, .q xs]) = some (.q (xs.drop k)) := by
  have ht : ∀ n : Nat, evF (.comp (.prim "gt") (.pair (.const (.n n)) (.sel 1))) (.q [.n k, .q xs]) =
      some (tv (decide (k < n))) := fun n => prim_gt_n n k
  rw [dropF, Compare.evF_cond_tv (ht 16), Compare.evF_cond_tv (ht 256)]
  by_cases h1 : k < 16
  · simp only [h1, decide_true, if_true]
    exact evF_dropBits (by decide) h1 hl
  by_cases h2 : k < 256
  · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
    exact evF_dropBits (by decide) h2 hl
  · simp only [h1, h2, decide_false, Bool.false_eq_true, if_false]
    exact evF_dropBits (by decide) h hl

theorem tests_prefix {cv cp : List Obj} (h : cp.length < 2 ^ 20) : Tests prefixF (.q [.q cv, .q cp]) (cp <+: cv) := by
  have hg : evF (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.comp (.prim "length") (.sel 1))))
      (.q [.q cv, .q cp]) = some (tv (decide (cv.length < cp.length))) := by
    rw [evF_comp, evF_pair, evF_comp, evF_comp, show evF (.sel 2) (.q [.q cv, .q cp]) = some (.q cp) from rfl,
      show evF (.sel 1) (.q [.q cv, .q cp]) = some (.q cv) from rfl, Option.bind_some, Option.bind_some, evF_prim,
      evF_prim, prim_length, prim_length]
    exact prim_gt_n _ _
  rw [Tests, prefixF, Compare.evF_cond_tv hg]
  by_cases hl : cv.length < cp.length
  · refine ⟨false, by simp only [hl, decide_true, if_true]; rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun hp => absurd hp.length_le (by omega)
  · refine ⟨Obj.beq (.q cv) (.q (cp ++ cv.drop cp.length)), ?_, ?_⟩
    · simp only [hl, decide_false, Bool.false_eq_true, if_false]
      have hd : evF (.comp dropF (.pair (.comp (.prim "length") (.sel 2)) (.sel 1))) (.q [.q cv, .q cp]) =
          some (.q (cv.drop cp.length)) := by
        rw [evF_comp, evF_pair, evF_comp, show evF (.sel 2) (.q [.q cv, .q cp]) = some (.q cp) from rfl,
          show evF (.sel 1) (.q [.q cv, .q cp]) = some (.q cv) from rfl, Option.bind_some, evF_prim, prim_length]
        exact evF_dropF h (by omega)
      rw [evF_comp, evF_pair, evF_comp, evF_pair, hd, show evF (.sel 2) (.q [.q cv, .q cp]) = some (.q cp) from rfl,
        show evF (.sel 1) (.q [.q cv, .q cp]) = some (.q cv) from rfl]
      simp only [Option.bind_some, evF_prim, prim_concat2, prim_eq]
    · rw [beq_rows, decide_eq_true_eq, List.prefix_iff_eq_append]
      exact eq_comm

/-! ### Whether a list stands in another -/

/-- A list's tails, longest first. -/
def ends : List Obj → List (List Obj)
  | [] => [[]]
  | x :: xs => (x :: xs) :: ends xs

theorem mem_ends {w : List Obj} : ∀ {xs : List Obj}, w ∈ ends xs ↔ w <:+ xs
  | [] => by simp [ends]
  | x :: xs => by rw [ends, List.mem_cons, mem_ends, List.suffix_cons_iff]

theorem ends_cons : ∀ xs : List Obj, ∃ l, ends xs = xs :: l
  | [] => ⟨[], rfl⟩
  | _ :: xs => ⟨ends xs, rfl⟩

theorem evF_tailsF (cv : List Obj) : evF tailsF (.q cv) = some (rowsO (ends cv)) := by
  let g := evF (.comp (.prim "apndl") (.pair (.comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))
    (.sel 2)))
  have hi : ∀ xs : List Obj, insO g (xs ++ [.q [.q []]]) = some (rowsO (ends xs)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨l, hl⟩ := ends_cons xs
      rw [List.cons_append, Agg.insO_cons g x (by simp), ih, Option.bind_some, ends, hl]
      rfl
  rw [tailsF, evF_comp]
  have hc : evF (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [.q [.q []]])))) (.q cv) =
      some (.q (cv ++ [.q [.q []]])) := by
    rw [evF_comp, evF_pair, evF_prim, prim_id]
    exact prim_concat2 _ _
  rw [hc, Option.bind_some]
  exact hi cv

theorem tests_infix {cv : List Obj} {c : Obj} {cs : List Obj} (h : (c :: cs).length < 2 ^ 20) :
    Tests infixF (.q [.q cv, .q (c :: cs)]) (c :: cs <:+: cv) := by
  let first : Row → Bool := fun w => match w with
    | [] => false
    | x :: _ => decide (x = c)
  have hf : ∀ w : Row, evF firstAgreesF (.q [.q (c :: cs), .q w]) = some (tv (first w)) := by
    intro w
    cases w with
    | nil => rfl
    | cons x w =>
      show prim "eq" (.q [x, c]) = _
      rw [prim_eq, beq_dec]
  have hp : ∀ w : Row, evF (.comp prefixF (.pair (.sel 2) (.sel 1))) (.q [.q (c :: cs), .q w]) =
      some (tv (decide (c :: cs <+: w))) := fun w => (tests_prefix h).is
  have hL : evF (.comp (.alpha (.comp prefixF (.pair (.sel 2) (.sel 1)))) (.comp (.filter firstAgreesF)
      (.comp (.prim "distl") (.pair (.sel 2) (.comp tailsF (.sel 1)))))) (.q [.q cv, .q (c :: cs)]) =
      some (.q (((ends cv).filter first).map fun w => tv (decide (c :: cs <+: w)))) := by
    have h0 : evF (.comp (.prim "distl") (.pair (.sel 2) (.comp tailsF (.sel 1)))) (.q [.q cv, .q (c :: cs)]) =
        some (.q ((ends cv).map fun w => .q [.q (c :: cs), .q w])) := by
      rw [evF_comp, evF_pair, evF_comp, show evF (.sel 1) (.q [.q cv, .q (c :: cs)]) = some (.q cv) from rfl,
        Option.bind_some, evF_tailsF]
      show prim "distl" (.q [.q (c :: cs), .q ((ends cv).map .q)]) = _
      rw [prim_distl, List.map_map]; rfl
    rw [evF_comp, evF_comp, h0, Option.bind_some, evF_filter _ _ (fun y hy => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      rw [hf]; rfl), Option.bind_some, List.filter_map, evF_alpha,
      mapM_map_some _ _ (fun w => tv (decide (c :: cs <+: w))) _ (fun w _ => hp w), Option.map_some]
    refine congrArg (fun l : List Row => some (Obj.q (l.map fun w => tv (decide (c :: cs <+: w)))))
      (List.filter_congr fun w _ => ?_)
    show holds (evF firstAgreesF (.q [.q (c :: cs), .q w])) = _
    rw [hf, holds_tv]
  refine ⟨_, by rw [infixF, evF_comp, evF_pair, hL]; exact prim_member _ _, ?_⟩
  rw [List.any_eq_true, List.infix_iff_prefix_suffix]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, _⟩, rfl⟩, ht⟩
    refine ⟨w, ?_, mem_ends.mp hw⟩
    by_cases hd : c :: cs <+: w
    · exact hd
    · simp only [hd, decide_false] at ht; cases ht
  · rintro ⟨w, hd, hs⟩
    refine ⟨_, ⟨w, ⟨mem_ends.mpr hs, ?_⟩, rfl⟩, by simp only [hd, decide_true]; rfl⟩
    cases w with
    | nil => simp at hd
    | cons x w => simp only [first, decide_eq_true_eq]; exact (List.cons_prefix_cons.mp hd).1.symm

/-! ### Texts -/

def charO (c : Char) : Obj := .a (String.singleton c)

theorem charO_inj {c d : Char} : charO c = charO d ↔ c = d := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  injection h with h
  simpa using congrArg String.toList h

theorem prefix_chars : ∀ a b : List Char, a.map charO <+: b.map charO ↔ a <+: b
  | [], b => by simp
  | x :: a, [] => by simp
  | x :: a, y :: b => by
    rw [List.map_cons, List.map_cons, List.cons_prefix_cons, List.cons_prefix_cons, charO_inj, prefix_chars a b]

theorem infix_chars (a : List Char) : ∀ b : List Char, a.map charO <:+: b.map charO ↔ a <:+: b
  | [] => by simp
  | y :: b => by
    rw [List.map_cons, List.infix_cons_iff, List.infix_cons_iff, ← List.map_cons, prefix_chars, infix_chars a b]

theorem chars_eq (t : String) : prim "chars" (.a t) = some (.q (t.toList.map charO)) := prim_chars t

theorem tests_text {p : Form} {R : List Char → List Char → Prop} (v t : String)
    (h : t.toList ≠ [] → Tests p (.q [.q (v.toList.map charO), .q (t.toList.map charO)]) (R t.toList v.toList)) :
    Tests (textP p) (.q [.a v, .a t]) (t ≠ "" ∧ R t.toList v.toList) := by
  have hn : evF (.comp (.prim "null") (.comp (.prim "chars") (.sel 2))) (.q [.a v, .a t]) =
      some (tv (t.toList.map charO).isEmpty) := by
    rw [evF_comp, evF_comp, show evF (.sel 2) (.q [.a v, .a t]) = some (.a t) from rfl, Option.bind_some, evF_prim,
      chars_eq, Option.bind_some, evF_prim, prim_null]
  rw [Tests, textP, Compare.evF_cond_tv hn, List.isEmpty_map]
  by_cases he : t.toList = []
  · refine ⟨false, by simp only [he, List.isEmpty_nil, if_true]; rfl, ?_⟩
    have : t = "" := String.toList_inj.mp (he.trans rfl)
    simp [this]
  · obtain ⟨b, hb, hr⟩ := h he
    refine ⟨b, ?_, ?_⟩
    · simp only [List.isEmpty_eq_false_iff.mpr he, Bool.false_eq_true, if_false]
      rw [evF_comp, evF_pair, evF_comp, evF_comp, show evF (.sel 1) (.q [.a v, .a t]) = some (.a v) from rfl,
        show evF (.sel 2) (.q [.a v, .a t]) = some (.a t) from rfl, Option.bind_some, Option.bind_some, evF_prim,
        evF_prim, chars_eq, chars_eq]
      exact hb
    · rw [hr]
      refine ⟨fun h => ⟨fun e => he ?_, h⟩, fun h => h.2⟩
      rw [e]; rfl

theorem evF_startsP (v t : String) (h : short t = true) :
    evF startsP (.q [.a v, .a t]) = some (tv (startsWith v t)) := by
  simp only [short, decide_eq_true_eq] at h
  refine Tests.is (P := t ≠ "" ∧ t.toList <+: v.toList) (tests_text (R := (· <+: ·)) v t fun _ => ?_)
  obtain ⟨b, hb, hp⟩ := tests_prefix (cv := v.toList.map charO) (cp := t.toList.map charO) (by simpa using h)
  exact ⟨b, hb, hp.trans (prefix_chars _ _)⟩

theorem evF_containsP (v t : String) (h : short t = true) :
    evF containsP (.q [.a v, .a t]) = some (tv (within v t)) := by
  simp only [short, decide_eq_true_eq] at h
  refine Tests.is (P := t ≠ "" ∧ t.toList <:+: v.toList) (tests_text (R := (· <:+: ·)) v t fun hn => ?_)
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hn
  have := tests_infix (cv := v.toList.map charO) (c := charO c) (cs := cs.map charO)
    (by rw [hc] at h; simpa using h)
  obtain ⟨b, hb, hp⟩ := this
  rw [hc, List.map_cons]
  exact ⟨b, hb, hp.trans (by rw [← List.map_cons, infix_chars])⟩

end Core.Ask
