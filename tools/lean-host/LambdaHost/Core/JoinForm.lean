import LambdaHost.Core.Compare
import LambdaHost.Core.Keyed
/-
A JOIN AS ROWS. Core.Join says what a rule derives with assignments: partial maps from variables to values, extended
leg by leg (derive). A form cannot hold a map; it holds sequences. So the join is run here over rows: the values of
the variables bound so far, in the order they were bound. Which variables are bound after each leg is known when the
rule is compiled, so every argument position of every leg is planned then (planArgs): a value it must be, the row
column or the earlier field of the same fact it must equal, or a new variable it binds; and each column of the row
after the leg is planned too, as the column of the row before it or the field of the fact it came from (Src). A said
leg that binds no variable the row lacks extends it by nothing, so the row is kept once where some fact matches: a
semi-join, which a form runs as one membership of the row's key among the facts' keys (legSemiF) rather than as a
pairing of each row with each fact.

rowsDerive runs that plan, and it is derive: the rows after each leg are the assignments after it, each read at the
variables bound (sim_fold), so the consequents answered are the same facts in the same order (rowsDerive_eq). The
plan is what the rule's form evaluates (Core.JoinForm's forms, below), so the form answers what derive answers. A
rule's comparisons keep the rows whose values pass them, each the test Core.Compare proves (passF).
-/
namespace Core.JoinForm
open Core.Join

/-- Where a column of a row being extended comes from: the row before, or the fact being joined. -/
inductive Src where
  | row (k : Nat)
  | fld (j : Nat)
deriving DecidableEq, Repr

def srcVal (r v : List String) : Src → Option String
  | .row k => r[k]?
  | .fld j => v[j]?

/-- What an argument position is checked against: a value, a column, or nothing (it binds a new variable). -/
inductive Chk where
  | val (c : String)
  | src (s : Src)
  | fresh
deriving DecidableEq, Repr

/-- A leg's arguments planned from position j, given the variables bound and where each one's value comes from: the
check at each position, and the variables bound after with their sources. -/
def planArgs : List Nat → List Src → Nat → List Arg → List Chk × List Nat × List Src
  | B, S, _, [] => ([], B, S)
  | B, S, j, .val c :: as => let p := planArgs B S (j + 1) as; (.val c :: p.1, p.2)
  | B, S, j, .var i :: as =>
    match B.idxOf? i with
    | some k => let p := planArgs B S (j + 1) as; (.src (S[k]?.getD (.row 0)) :: p.1, p.2)
    | none => let p := planArgs (B ++ [i]) (S ++ [.fld j]) (j + 1) as; (.fresh :: p.1, p.2)

def chkB (r v : List String) (j : Nat) : Chk → Bool
  | .val c => v[j]? == some c
  | .src s => srcVal r v s == v[j]?
  | .fresh => true

def chksOk (r v : List String) : Nat → List Chk → Bool
  | _, [] => true
  | j, c :: cs => chkB r v j c && chksOk r v (j + 1) cs

/-- The row's columns as sources: column k of the row before is column k after. -/
def rowSrcs (m : Nat) : List Src := (List.range m).map .row

/-- A leg's plan given the variables bound before it. -/
def planLeg (B : List Nat) (l : Leg) : List Chk × List Nat × List Src := planArgs B (rowSrcs B.length) 0 l.args

/-- A row joined with a fact under a plan: where the fact has the leg's arity and every check holds, the row after. -/
def rowMatch (n : Nat) (chks : List Chk) (S' : List Src) (r v : List String) : Option (List String) :=
  if v.length = n && chksOk r v 0 chks then S'.mapM (srcVal r v) else none

/-- Whether every variable among a leg's arguments is one of the variables B bound before it. -/
def boundIn (B : List Nat) (as : List Arg) : Bool :=
  as.all fun a => match a with
    | .var i => decide (i ∈ B)
    | .val _ => true

/-- One leg over rows: a said leg joins each row with each fact it matches, or, where it binds no variable the rows
lack, keeps each row some fact matches, once; a denied leg keeps the rows no fact matches, and binds nothing. -/
def rowStep (P : List Fact) (st : List Nat × List (List String)) (l : Leg) : List Nat × List (List String) :=
  let p := planLeg st.1 l
  if l.neg then (st.1, st.2.filter fun r => (ofType P l.ft).all fun v => (rowMatch l.args.length p.1 p.2.2 r v).isNone)
  else if boundIn st.1 l.args then
    (p.2.1, st.2.filter fun r => (ofType P l.ft).any fun v => (rowMatch l.args.length p.1 p.2.2 r v).isSome)
  else (p.2.1, st.2.flatMap fun r => (ofType P l.ft).filterMap (rowMatch l.args.length p.1 p.2.2 r))

/-- A consequent's arguments read off a row. -/
def outVal (B : List Nat) (r : List String) : Arg → Option String
  | .var i => (B.idxOf? i).bind fun k => r[k]?
  | .val c => some c

/-- Whether a row satisfies the comparisons, each argument read off it. -/
def cmpsRow (B : List Nat) (r : List String) (cs : List Comp) : Bool :=
  cs.all fun c => match outVal B r c.a, outVal B r c.b with
    | some x, some y => Join.holds c.op x y
    | _, _ => false

/-- What the rule derives, run over rows. -/
def rowsDerive (P : List Fact) (jr : JRule) : List Fact :=
  let st := jr.legs.foldl (rowStep P) ([], [[]])
  st.2.filterMap fun r => if cmpsRow st.1 r jr.cmps then (jr.out.mapM (outVal st.1 r)).map (jr.head, ·) else none

/-! ### The rows are the assignments -/

/-- An assignment binds exactly the variables B. -/
def Dom (e : Env) (B : List Nat) : Prop := ∀ i, (e.lookup i).isSome ↔ i ∈ B

/-- An assignment read at the variables B, in order. -/
def toRow (B : List Nat) (e : Env) : List String := B.map fun i => (e.lookup i).getD ""

/-- While a leg is matched: e binds B, and each bound variable's value is what its source reads. -/
def Rel (e : Env) (B : List Nat) (S : List Src) (r v : List String) : Prop :=
  Dom e B ∧ S.length = B.length ∧ ∀ (k i : Nat), B[k]? = some i → e.lookup i = S[k]?.bind (srcVal r v)

theorem idxOf?_get {B : List Nat} {i k : Nat} (h : B.idxOf? i = some k) : B[k]? = some i := by
  rw [List.idxOf?] at h
  have := List.findIdx?_eq_some_iff_getElem.mp h
  obtain ⟨hk, hb, _⟩ := this
  rw [List.getElem?_eq_getElem hk]
  simpa using hb

theorem idxOf?_none {B : List Nat} {i : Nat} (h : B.idxOf? i = none) : i ∉ B := by
  intro hm
  rw [List.idxOf?, List.findIdx?_eq_none_iff] at h
  simpa using h i hm

/-- An assignment binding B binds every variable of a leg's arguments exactly where B holds them all. -/
theorem boundB_dom {e : Env} {B : List Nat} (hd : Dom e B) (as : List Arg) : Join.boundB e as = boundIn B as := by
  unfold Join.boundB boundIn
  congr 1
  funext a
  cases a with
  | var i => exact Bool.eq_iff_iff.mpr (by simpa using hd i)
  | val c => rfl

/-- A leg whose variables are all bound before it binds none: its plan leaves the variables and their sources. -/
theorem planArgs_bound : ∀ (B : List Nat) (S : List Src) (j : Nat) (as : List Arg), boundIn B as = true →
    (planArgs B S j as).2 = (B, S)
  | _, _, _, [], _ => rfl
  | B, S, j, .val c :: as, h => by
    simp only [boundIn, List.all_cons, Bool.true_and] at h
    exact planArgs_bound B S (j + 1) as h
  | B, S, j, .var i :: as, h => by
    simp only [boundIn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hk : B.idxOf? i with
    | none => exact absurd h.1 (idxOf?_none hk)
    | some k => simp only [planArgs, hk]; exact planArgs_bound B S (j + 1) as h.2

theorem planLeg_bound {B : List Nat} {l : Leg} (h : boundIn B l.args = true) : (planLeg B l).2.1 = B := by
  simp only [planLeg, planArgs_bound B (rowSrcs B.length) 0 l.args h]

theorem matchArgs_len : ∀ {e : Env} {as : List Arg} {vs : List String}, vs.length ≠ as.length →
    matchArgs e as vs = none
  | _, [], [], h => absurd rfl h
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | e, a :: as, x :: xs, h => by
    simp only [matchArgs]
    cases matchArg e a x with
    | none => rfl
    | some e' => exact matchArgs_len (by simpa using h)

theorem drop_cons {v : List String} {j : Nat} (h : j < v.length) : v.drop j = v[j] :: v.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]

/-- Matching a leg's arguments from position j against an assignment is checking its plan: the match succeeds exactly
when every check holds, and the assignment it answers is related to the plan's variables and sources. -/
theorem leg_sim (r v : List String) : ∀ (as : List Arg) (j : Nat) (B : List Nat) (S : List Src) (e : Env),
    Rel e B S r v → v.length = j + as.length →
    (matchArgs e as (v.drop j)).isSome = chksOk r v j (planArgs B S j as).1 ∧
      ∀ e', matchArgs e as (v.drop j) = some e' → Rel e' (planArgs B S j as).2.1 (planArgs B S j as).2.2 r v
  | [], j, B, S, e, hr, hl => by
    have : v.drop j = [] := List.drop_eq_nil_of_le (by simp at hl; omega)
    simp only [this, matchArgs, planArgs, chksOk, Option.isSome_some, true_and]
    intro e' he'; cases he'; exact hr
  | a :: as, j, B, S, e, hr, hl => by
    have hj : j < v.length := by simp at hl; omega
    rw [drop_cons hj]
    have hl' : v.length = (j + 1) + as.length := by simp at hl; omega
    cases a with
    | val c =>
      simp only [planArgs, chksOk, chkB, matchArgs, matchArg]
      rw [List.getElem?_eq_getElem hj]
      by_cases hc : c = v[j]
      · subst hc
        have ih := leg_sim r v as (j + 1) B S e hr hl'
        simp only [ite_true, Option.bind_some, beq_self_eq_true, Bool.true_and]
        exact ih
      · have hc' : (some v[j] == some c) = false := by simp; exact fun h => hc h.symm
        simp only [hc, ite_false, Option.bind_none, Option.isSome_none, hc', Bool.false_and, true_and]
        intro e' he'; cases he'
    | var i =>
      cases hk : B.idxOf? i with
      | some k =>
        have hBk := idxOf?_get hk
        have hlk := hr.2.2 k i hBk
        have hkS : k < S.length := by
          rw [hr.2.1]; exact (List.getElem?_eq_some_iff.mp hBk).1
        rw [List.getElem?_eq_getElem hkS, Option.bind_some] at hlk
        have hsome : (srcVal r v S[k]).isSome := by
          rw [← hlk]; exact (hr.1 i).mpr (List.mem_of_getElem? hBk)
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        simp only [planArgs, hk, chksOk, chkB, matchArgs, matchArg]
        rw [hlk, hw, List.getElem?_eq_getElem hkS, Option.getD_some, hw, List.getElem?_eq_getElem hj]
        by_cases hc : w = v[j]
        · subst hc
          simp only [ite_true, Option.bind_some, beq_self_eq_true, Bool.true_and]
          exact leg_sim r v as (j + 1) B S e hr hl'
        · have hc' : (some w == some v[j]) = false := by simp [hc]
          simp only [hc, ite_false, Option.bind_none, Option.isSome_none, hc', Bool.false_and, true_and]
          intro e' he'; cases he'
      | none =>
        have hnot := idxOf?_none hk
        have hnone : e.lookup i = none := by
          cases h : e.lookup i with
          | none => rfl
          | some w => exact absurd ((hr.1 i).mp (by simp [h])) hnot
        have hr' : Rel ((i, v[j]) :: e) (B ++ [i]) (S ++ [.fld j]) r v := by
          refine ⟨?_, by simp [hr.2.1], ?_⟩
          · intro i'
            rw [lookup_cons]
            by_cases hi : i' = i
            · subst hi; simp
            · simp [hi, hr.1 i']
          · intro k i' hk'
            rw [lookup_cons]
            rcases Nat.lt_or_ge k B.length with hkl | hkl
            · rw [List.getElem?_append_left hkl] at hk'
              have hne : i' ≠ i := fun h => hnot (h ▸ List.mem_of_getElem? hk')
              rw [if_neg hne, hr.2.2 k i' hk', List.getElem?_append_left (by rw [hr.2.1]; exact hkl)]
            · rw [List.getElem?_append_right hkl] at hk'
              have hk0 : k - B.length = 0 := by
                rcases Nat.lt_or_ge (k - B.length) 1 with h | h
                · omega
                · rw [List.getElem?_eq_none (by simp; omega)] at hk'; cases hk'
              rw [hk0] at hk'
              simp at hk'; subst hk'
              rw [if_pos rfl, List.getElem?_append_right (by rw [hr.2.1]; exact hkl), hr.2.1, hk0]
              simp [srcVal, List.getElem?_eq_getElem hj]
        simp only [planArgs, hk, chksOk, chkB, matchArgs, matchArg, hnone, Option.bind_some, Bool.true_and]
        exact leg_sim r v as (j + 1) (B ++ [i]) (S ++ [.fld j]) _ hr' hl'

theorem toRow_get {B : List Nat} {e : Env} (hd : Dom e B) {k i : Nat} (h : B[k]? = some i) :
    (toRow B e)[k]? = e.lookup i := by
  have hk : k < B.length := (List.getElem?_eq_some_iff.mp h).1
  have hi : B[k] = i := by simpa [List.getElem?_eq_getElem hk] using h
  have hs := (hd i).mpr (hi ▸ List.getElem_mem hk)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  simp [toRow, List.getElem?_map, List.getElem?_eq_getElem hk, hi, hw]

/-- An assignment binding B, with its own row, is related to the plan's starting sources. -/
theorem rel_start {B : List Nat} {e : Env} (hd : Dom e B) (v : List String) :
    Rel e B (rowSrcs B.length) (toRow B e) v := by
  refine ⟨hd, by simp [rowSrcs], ?_⟩
  intro k i hk
  have hkl : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
  simp [rowSrcs, List.getElem?_map, List.getElem?_range hkl, srcVal, toRow_get hd hk]

theorem mapM_of_get {α β : Type} (f : α → Option β) : ∀ (S : List α) (L : List β), S.length = L.length →
    (∀ k (h1 : k < S.length) (h2 : k < L.length), f S[k] = some L[k]) → S.mapM f = some L
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | s :: S, x :: L, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    have hr := mapM_of_get f S L (by simpa using hl) (fun k h1 h2 => h (k + 1) (by simp; omega) (by simp; omega))
    simp only [List.getElem_cons_zero] at h0
    simp [List.mapM_cons, h0, hr]

/-- Keeping each element as itself or as nothing is a filter. -/
theorem flatMap_ite_single {α : Type} (q : α → Bool) : ∀ L : List α,
    (L.flatMap fun e => if q e then [e] else []) = L.filter q
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.filter_cons, flatMap_ite_single q xs]
    split <;> simp

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (by simp), flatMap_congr' xs (fun y hy => h y (by simp [hy]))]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (by simp), filterMap_congr' xs (fun y hy => h y (by simp [hy]))]

/-- After a match, the row the plan's sources read is the assignment read at the variables bound. -/
theorem rel_row {e : Env} {B : List Nat} {S : List Src} {r v : List String} (h : Rel e B S r v) :
    S.mapM (srcVal r v) = some (toRow B e) := by
  obtain ⟨hd, hlen, hk⟩ := h
  apply mapM_of_get _ S (toRow B e) (by simp [toRow, hlen])
  intro k h1 h2
  have hkB : k < B.length := by rw [← hlen]; exact h1
  have hb : B[k]? = some B[k] := List.getElem?_eq_getElem hkB
  have := hk k B[k] hb
  rw [List.getElem?_eq_getElem h1, Option.bind_some] at this
  rw [← this]
  have hs := (hd B[k]).mpr (List.getElem_mem _)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  simp [toRow, hw]

theorem planArgs_len : ∀ (B : List Nat) (S : List Src) (j : Nat) (as : List Arg),
    (planArgs B S j as).1.length = as.length
  | _, _, _, [] => rfl
  | B, S, j, .val c :: as => by simp [planArgs, planArgs_len B S (j + 1) as]
  | B, S, j, .var i :: as => by
    cases h : B.idxOf? i <;> simp [planArgs, h, planArgs_len]

/-- A fact matches a leg on an assignment exactly when it matches the plan on the assignment's row, and the row after
is the new assignment's. -/
theorem match_sim {B : List Nat} {e : Env} (hd : Dom e B) (l : Leg) (v : List String) :
    (matchArgs e l.args v).map (fun e' => toRow (planLeg B l).2.1 e') =
      rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 (toRow B e) v ∧
    ∀ e', matchArgs e l.args v = some e' → Dom e' (planLeg B l).2.1 := by
  by_cases hlen : v.length = l.args.length
  · have hs := leg_sim (toRow B e) v l.args 0 B (rowSrcs B.length) e (rel_start hd v) (by simpa using hlen)
    simp only [List.drop_zero] at hs
    obtain ⟨hiff, hrel⟩ := hs
    refine ⟨?_, fun e' he' => (hrel e' he').1⟩
    unfold rowMatch planLeg
    cases hm : matchArgs e l.args v with
    | none =>
      rw [hm] at hiff
      simp only [Option.isSome_none] at hiff
      simp [hlen, ← hiff]
    | some e' =>
      rw [hm] at hiff
      simp only [Option.isSome_some] at hiff
      simp only [hlen, decide_true, ← hiff, Bool.and_self, ite_true, Option.map_some]
      exact (rel_row (hrel e' hm)).symm
  · refine ⟨?_, fun e' he' => by rw [matchArgs_len hlen] at he'; cases he'⟩
    rw [matchArgs_len hlen]
    simp [rowMatch, hlen]

/-- One leg over rows is one leg over the assignments, each read at the variables bound. -/
theorem step_sim (P : List Fact) (l : Leg) (B : List Nat) (envs : List Env) (hd : ∀ e ∈ envs, Dom e B) :
    rowStep P (B, envs.map (toRow B)) l =
        ((rowStep P (B, envs.map (toRow B)) l).1, (step P envs l).map (toRow (rowStep P (B, envs.map (toRow B)) l).1)) ∧
      ∀ e ∈ step P envs l, Dom e (rowStep P (B, envs.map (toRow B)) l).1 := by
  by_cases hn : l.neg = true
  · have h1 : (rowStep P (B, envs.map (toRow B)) l).1 = B := by simp [rowStep, hn]
    rw [h1]
    refine ⟨?_, ?_⟩
    · simp only [rowStep, hn, ite_true, step, List.filter_map, Prod.mk.injEq, true_and]
      congr 1
      apply List.filter_congr
      intro e he
      simp only [Function.comp_apply]
      congr 1
      funext v
      rw [← (match_sim (hd e he) l v).1]
      cases matchArgs e l.args v <;> rfl
    · intro e he
      simp only [step, hn, ite_true, List.mem_filter] at he
      exact hd e he.1
  · have hn' : l.neg = false := by simpa using hn
    have h1 : (rowStep P (B, envs.map (toRow B)) l).1 = (planLeg B l).2.1 := by
      unfold rowStep; simp only [hn', Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    rw [h1]
    refine ⟨?_, ?_⟩
    · by_cases hb : boundIn B l.args = true
      · have hc : ∀ e ∈ envs, (if Join.boundB e l.args then
            (if (ofType P l.ft).any (fun v => (Join.matchArgs e l.args v).isSome) then [e] else [])
            else (ofType P l.ft).filterMap (Join.matchArgs e l.args)) =
            if (ofType P l.ft).any (fun v => (Join.matchArgs e l.args v).isSome) then [e] else [] :=
          fun e he => by rw [boundB_dom (hd e he), hb]; rfl
        simp only [rowStep, hn', Bool.false_eq_true, ite_false, hb, ite_true, step, Prod.mk.injEq, true_and]
        rw [flatMap_congr' envs hc, flatMap_ite_single, planLeg_bound hb, List.filter_map]
        congr 1
        apply List.filter_congr
        intro e he
        simp only [Function.comp_apply]
        congr 1
        funext v
        rw [← (match_sim (hd e he) l v).1]
        cases Join.matchArgs e l.args v <;> rfl
      · have hb' : boundIn B l.args = false := by simpa using hb
        simp only [rowStep, hn', Bool.false_eq_true, ite_false, hb', step, Prod.mk.injEq, true_and,
          List.flatMap_map, List.map_flatMap]
        apply flatMap_congr'
        intro e he
        rw [boundB_dom (hd e he), hb']
        simp only [Bool.false_eq_true, ite_false, List.map_filterMap]
        apply filterMap_congr'
        intro v _
        exact ((match_sim (hd e he) l v).1).symm
    · intro e' he'
      obtain ⟨e, he, v, _, hm⟩ := (Join.mem_step_pos hn').mp he'
      exact (match_sim (hd e he) l v).2 e' hm

/-- The rows after the legs are the assignments after them, each read at the variables bound. -/
theorem sim_fold (P : List Fact) : ∀ (legs : List Leg) (B : List Nat) (envs : List Env), (∀ e ∈ envs, Dom e B) →
    (legs.foldl (rowStep P) (B, envs.map (toRow B))).2 =
        (legs.foldl (step P) envs).map (toRow (legs.foldl (rowStep P) (B, envs.map (toRow B))).1) ∧
      ∀ e ∈ legs.foldl (step P) envs, Dom e (legs.foldl (rowStep P) (B, envs.map (toRow B))).1
  | [], B, envs, hd => by simpa using hd
  | l :: ls, B, envs, hd => by
    obtain ⟨hs, hd'⟩ := step_sim P l B envs hd
    simp only [List.foldl_cons]
    rw [hs]
    exact sim_fold P ls _ (step P envs l) hd'

/-- A consequent's argument read off an assignment's row is the argument under the assignment. -/
theorem outVal_row {B : List Nat} {e : Env} (hd : Dom e B) (a : Arg) : outVal B (toRow B e) a = inst e a := by
  cases a with
  | val c => rfl
  | var i =>
    simp only [outVal, inst]
    cases hk : B.idxOf? i with
    | some k => simp [toRow_get hd (idxOf?_get hk)]
    | none =>
      have hn := idxOf?_none hk
      cases h : e.lookup i with
      | none => rfl
      | some w => exact absurd ((hd i).mp (by simp [h])) hn

/-- Run over rows, the rule derives what it derives over assignments. -/
theorem rowsDerive_eq (P : List Fact) (jr : JRule) : rowsDerive P jr = derive P jr := by
  have hd0 : ∀ e ∈ ([[]] : List Env), Dom e [] := by
    intro e he; simp at he; subst he; intro i; simp
  obtain ⟨hrows, hdom⟩ := sim_fold P jr.legs [] [[]] hd0
  have h0 : ([[]] : List Env).map (toRow []) = [[]] := rfl
  rw [h0] at hrows hdom
  unfold rowsDerive derive envsOf
  simp only
  rw [hrows, List.filterMap_map]
  apply filterMap_congr'
  intro e he
  simp only [Function.comp_apply]
  have : outVal (jr.legs.foldl (rowStep P) ([], [[]])).1
      (toRow (jr.legs.foldl (rowStep P) ([], [[]])).1 e) = inst e := by
    funext a; exact outVal_row (hdom e he) a
  rw [this]
  have hc : cmpsRow (jr.legs.foldl (rowStep P) ([], [[]])).1
      (toRow (jr.legs.foldl (rowStep P) ([], [[]])).1 e) jr.cmps = cmpsOk e jr.cmps := by
    unfold cmpsRow cmpsOk
    rw [this]
    congr 1
  rw [hc]

/-! ### The forms

A leg's form works on a pair ⟨row, fact⟩, each a sequence of atoms: a value of the fact at position j is selector j+1
of the second; a column k of the row, selector k+1 of the first. -/

/-- A row and a fact, as the pair a leg's test reads. -/
def pr (r v : List String) : Obj := .q [row r, row v]

def fieldF (j : Nat) : Form := .comp (.sel (j + 1)) (.sel 2)
def colOf (k : Nat) : Form := .comp (.sel (k + 1)) (.sel 1)

def srcF : Src → Form
  | .row k => colOf k
  | .fld j => fieldF j

def eqF (a b : Form) : Form := .comp (.prim "eq") (.pair a b)

def chkF (j : Nat) : Chk → Form
  | .val c => eqF (fieldF j) (.const (.a c))
  | .src s => eqF (srcF s) (fieldF j)
  | .fresh => .const T

def chksF : Nat → List Chk → Form
  | _, [] => .const T
  | j, c :: cs => and2 (chkF j c) (chksF (j + 1) cs)

/-- A leg's test: the fact has the leg's arity, and every check holds. -/
def testF (n : Nat) (chks : List Chk) : Form :=
  .cond (eqF (.comp (.prim "length") (.sel 2)) (.const (.n n))) (chksF 0 chks) (.const F)

/-- The row after a match: each column from its source. -/
def projF (S : List Src) : Form := listF (S.map srcF)

theorem sel2 (x y : Obj) : evF (.sel 2) (.q [x, y]) = some y := rfl
theorem sel1 (x y : Obj) : evF (.sel 1) (.q [x, y]) = some x := rfl

theorem sel_row (k : Nat) (r : List String) : evF (.sel (k + 1)) (row r) = r[k]?.map Obj.a := by
  simp [row, evF_sel, row_get]

theorem evF_srcF (r v : List String) (s : Src) : evF (srcF s) (pr r v) = (srcVal r v s).map Obj.a := by
  cases s with
  | row k => simp only [srcF, colOf, evF_comp, pr, sel1, Option.bind_some, sel_row, srcVal]
  | fld j => simp only [srcF, fieldF, evF_comp, pr, sel2, Option.bind_some, sel_row, srcVal]

theorem evF_eqF_atoms (a b : Form) (x : Obj) (s t : String) (ha : evF a x = some (.a s)) (hb : evF b x = some (.a t)) :
    evF (eqF a b) x = some (tv (s == t)) := by
  simp only [eqF, evF_comp, evF_pair, ha, hb, Option.bind_some, evF_prim, prim_eq, beq_atoms]

/-- A check where the fact has position j and a column it names resolves: whether it holds. -/
theorem evF_chkF (r v : List String) (j : Nat) (c : Chk) (hj : j < v.length)
    (hs : ∀ s, c = .src s → (srcVal r v s).isSome) : evF (chkF j c) (pr r v) = some (tv (chkB r v j c)) := by
  have hv : evF (fieldF j) (pr r v) = some (.a v[j]) := by
    simp [fieldF, evF_comp, pr, sel2, sel_row, List.getElem?_eq_getElem hj]
  cases c with
  | val c =>
    rw [chkF, evF_eqF_atoms _ _ _ v[j] c hv (evF_const _ _)]
    simp [chkB, List.getElem?_eq_getElem hj]
  | src s =>
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs s rfl)
    rw [chkF, evF_eqF_atoms _ _ _ w v[j] (by rw [evF_srcF, hw]; rfl) hv]
    simp [chkB, hw, List.getElem?_eq_getElem hj]
  | fresh => rfl

/-- Every source a check names resolves on a row and a fact. -/
def Resolves (r v : List String) (cs : List Chk) : Prop := ∀ c ∈ cs, ∀ s, c = .src s → (srcVal r v s).isSome

theorem evF_chksF (r v : List String) : ∀ (j : Nat) (cs : List Chk), j + cs.length ≤ v.length → Resolves r v cs →
    evF (chksF j cs) (pr r v) = some (tv (chksOk r v j cs))
  | _, [], _, _ => rfl
  | j, c :: cs, hl, hr => by
    have hj : j < v.length := by simp at hl; omega
    rw [chksF, and2, evF_comp, evF_pair, evF_chkF r v j c hj (hr c (by simp)),
      evF_chksF r v (j + 1) cs (by simp at hl; omega) (fun c' hc' => hr c' (by simp [hc']))]
    simp only [Option.bind_some, evF_prim, prim_and, chksOk]

theorem evF_testF (r v : List String) (n : Nat) (cs : List Chk) (hn : cs.length = n)
    (hr : v.length = n → Resolves r v cs) :
    evF (testF n cs) (pr r v) = some (tv (decide (v.length = n) && chksOk r v 0 cs)) := by
  have hlen : evF (eqF (.comp (.prim "length") (.sel 2)) (.const (.n n))) (pr r v) = some (tv (v.length == n)) := by
    simp [eqF, evF_comp, evF_pair, pr, sel2, row, evF_prim, prim, evF_const, prim_eq, Obj.beq]
  by_cases h : v.length = n
  · rw [testF, evF_cond_T _ _ _ _ (by rw [hlen]; simp [h, tv]), evF_chksF r v 0 cs (by omega) (hr h)]
    simp [h]
  · rw [testF, evF_cond_F _ _ _ _ (by rw [hlen]; simp [h, tv])]
    simp [h, evF_const, tv]

theorem evF_projF (r v : List String) (S : List Src) :
    evF (projF S) (pr r v) = (S.mapM (srcVal r v)).map row := by
  rw [projF, evF_listF]
  induction S with
  | nil => rfl
  | cons s S ih =>
    simp only [List.map_cons, List.mapM_cons, evF_srcF]
    cases hs : srcVal r v s with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.bind_some]
      cases hm : (S.map srcF).mapM (fun f => evF f (pr r v)) with
      | none =>
        rw [hm] at ih
        cases hm' : S.mapM (srcVal r v) with
        | none => rfl
        | some ws => rw [hm'] at ih; cases ih
      | some us =>
        rw [hm] at ih
        cases hm' : S.mapM (srcVal r v) with
        | none => rw [hm'] at ih; cases ih
        | some ws =>
          rw [hm'] at ih
          simp only [Option.map_some, Option.some.injEq, row, Obj.q.injEq] at ih
          simp [row, ih]

/-! ### Every source a plan names is there -/

/-- A source within a row of m columns and the fact's first n positions. -/
def Scoped (m n : Nat) : Src → Prop
  | .row k => k < m
  | .fld j => j < n

theorem scoped_mono {m n n' : Nat} {s : Src} (h : Scoped m n s) (hn : n ≤ n') : Scoped m n' s := by
  cases s <;> simp [Scoped] at h ⊢ <;> omega

theorem srcVal_some {r v : List String} {s : Src} (h : Scoped r.length v.length s) : (srcVal r v s).isSome := by
  cases s with
  | row k => simp [srcVal, List.getElem?_eq_getElem (show k < r.length from h)]
  | fld j => simp [srcVal, List.getElem?_eq_getElem (show j < v.length from h)]

theorem plan_scoped (m : Nat) : ∀ (as : List Arg) (j : Nat) (B : List Nat) (S : List Src),
    S.length = B.length → (∀ s ∈ S, Scoped m j s) →
    (∀ c ∈ (planArgs B S j as).1, ∀ s, c = .src s → Scoped m (j + as.length) s) ∧
      (∀ s ∈ (planArgs B S j as).2.2, Scoped m (j + as.length) s) ∧
      (planArgs B S j as).2.2.length = (planArgs B S j as).2.1.length
  | [], j, B, S, hl, hs => ⟨by simp [planArgs], by simpa [planArgs] using hs, by simpa [planArgs] using hl⟩
  | .val c :: as, j, B, S, hl, hs => by
    obtain ⟨h1, h2, h3⟩ := plan_scoped m as (j + 1) B S hl (fun s hm => scoped_mono (hs s hm) (by omega))
    refine ⟨?_, ?_, by simpa [planArgs] using h3⟩
    · intro c' hc' s hcs
      simp only [planArgs, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · cases hcs
      · exact scoped_mono (h1 c' hc' s hcs) (by simp; omega)
    · intro s hm; exact scoped_mono (h2 s (by simpa [planArgs] using hm)) (by simp; omega)
  | .var i :: as, j, B, S, hl, hs => by
    cases hk : B.idxOf? i with
    | some k =>
      obtain ⟨h1, h2, h3⟩ := plan_scoped m as (j + 1) B S hl (fun s hm => scoped_mono (hs s hm) (by omega))
      have hkS : k < S.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp (idxOf?_get hk)).1
      refine ⟨?_, ?_, by simpa [planArgs, hk] using h3⟩
      · intro c' hc' s hcs
        simp only [planArgs, hk, List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · simp only [Chk.src.injEq] at hcs
          subst hcs
          rw [List.getElem?_eq_getElem hkS, Option.getD_some]
          exact scoped_mono (hs _ (List.getElem_mem hkS)) (by simp)
        · exact scoped_mono (h1 c' hc' s hcs) (by simp; omega)
      · intro s hm; exact scoped_mono (h2 s (by simpa [planArgs, hk] using hm)) (by simp; omega)
    | none =>
      obtain ⟨h1, h2, h3⟩ := plan_scoped m as (j + 1) (B ++ [i]) (S ++ [.fld j]) (by simp [hl])
        (fun s hm => by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact scoped_mono (hs s hm) (by omega)
          · simp [Scoped])
      refine ⟨?_, ?_, by simpa [planArgs, hk] using h3⟩
      · intro c' hc' s hcs
        simp only [planArgs, hk, List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · cases hcs
        · exact scoped_mono (h1 c' hc' s hcs) (by simp; omega)
      · intro s hm; exact scoped_mono (h2 s (by simpa [planArgs, hk] using hm)) (by simp; omega)

theorem mapM_isSome {α β : Type} (f : α → Option β) : ∀ (S : List α), (∀ s ∈ S, (f s).isSome) → (S.mapM f).isSome
  | [], _ => rfl
  | s :: S, h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h s (by simp))
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp (mapM_isSome f S (fun t ht => h t (by simp [ht])))
    simp [List.mapM_cons, hw, hws]

/-- A leg's plan from a row of the bound variables: every check's source resolves on a fact of the leg's arity, the
row after has a column for each variable bound after, and every column resolves. -/
theorem planLeg_scoped (B : List Nat) (l : Leg) :
    (∀ c ∈ (planLeg B l).1, ∀ s, c = .src s → Scoped B.length l.args.length s) ∧
      (∀ s ∈ (planLeg B l).2.2, Scoped B.length l.args.length s) ∧
      (planLeg B l).2.2.length = (planLeg B l).2.1.length := by
  have := plan_scoped B.length l.args 0 B (rowSrcs B.length) (by simp [rowSrcs])
    (fun s hs => by simp [rowSrcs] at hs; obtain ⟨k, hk, rfl⟩ := hs; exact hk)
  simpa [planLeg] using this

/-- On a row of the bound variables and a fact of the leg's arity, the test answers whether the fact matches. -/
theorem evF_legTest (B : List Nat) (l : Leg) (r v : List String) (hr : r.length = B.length) :
    evF (testF l.args.length (planLeg B l).1) (pr r v) =
      some (tv (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome) := by
  obtain ⟨h1, h2, _⟩ := planLeg_scoped B l
  rw [evF_testF r v _ _ (by simp [planLeg, planArgs_len])]
  · unfold rowMatch
    by_cases hv : v.length = l.args.length
    · have hm : ((planLeg B l).2.2.mapM (srcVal r v)).isSome :=
        mapM_isSome _ _ (fun s hs => srcVal_some (by rw [hr, hv]; exact h2 s hs))
      by_cases hc : chksOk r v 0 (planLeg B l).1 = true
      · simp [hv, hc, hm]
      · simp [hv, hc]
    · simp [hv]
  · intro hv c hc s hcs
    exact srcVal_some (by rw [hr, hv]; exact h1 c hc s hcs)

/-! ### A leg's form -/

/-- The state over any population object: the rows so far, and the object its legs read their facts from. -/
def stX (rows : List (List String)) (X : Obj) : Obj := .q [.q (rows.map row), X]

/-- The positions of a leg's checks that compare the fact with a column of the row, each with that column. -/
def keyIdx : Nat → List Chk → List (Nat × Nat)
  | _, [] => []
  | j, .src (.row k) :: cs => (j, k) :: keyIdx (j + 1) cs
  | j, .val _ :: cs => keyIdx (j + 1) cs
  | j, .src (.fld _) :: cs => keyIdx (j + 1) cs
  | j, .fresh :: cs => keyIdx (j + 1) cs

/-- A check, less any comparison with the row. -/
def dropRow : Chk → Chk
  | .src (.row _) => .fresh
  | .val c => .val c
  | .src (.fld j) => .src (.fld j)
  | .fresh => .fresh

/-- A row's key: the columns a leg's checks compare the fact with, in the order of the positions that name them. -/
def rowKeyF (cs : List Chk) : Form := listF ((keyIdx 0 cs).map fun p => .sel (p.2 + 1))

/-- A fact's key: the positions a leg's checks compare with the row, in order. -/
def factKeyF (cs : List Chk) : Form := listF ((keyIdx 0 cs).map fun p => .sel (p.1 + 1))

/-- Whether a fact can pass a leg's test with some row: it has the leg's arity, and every check that reads no row
holds. -/
def factOkF (n : Nat) (cs : List Chk) : Form := .comp (testF n (cs.map dropRow)) (.pair (.const (.q [])) (.prim "id"))

/-- The facts a form answers over the state whose key is the key of one of its rows: the rows' keys are formed once,
and each fact asks whether its own is among them, one membership rather than a pairing with every row. Where the
leg compares the fact with no column of the row, every fact is kept. A fact a row matches has that row's key
(rowKey_of_rowMatch), so the facts dropped are facts no row matches (evF_keyedF). -/
def keyedF (cs : List Chk) (facts : Form) : Form :=
  match keyIdx 0 cs with
  | [] => facts
  | _ :: _ => .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member")
      (.pair (.comp (factKeyF cs) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair facts (.comp (.alpha (rowKeyF cs)) (.sel 1)))))

/-- The fewest rows for which a leg looks its facts up by key. Past it, sorting the facts by key once and looking up
each row's key (theta:keyed, theta:at_key, theta:has_key) costs the number of facts times its log, some hundreds of
comparisons for each fact. Asking each fact whether its key is a row's costs the number of facts times the number of
rows. -/
def keyedMin : Nat := 128

/-- On a leg's rows and facts, whether the leg looks its facts up by key: it has more than keyedMin rows, and fewer
facts than theta:keyed numbers (keyedP). -/
def byKeyF : Form :=
  Compare.andF (Compare.gtF (.comp (.prim "length") (.sel 1)) (.const (.n keyedMin)))
    (Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2)))

/-- A leg's facts indexed by key, on its rows and facts: each fact as its key and itself, sorted by the key's text
(theta:keyed). -/
def factIndexF (cs : List Chk) : Form :=
  .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.comp (.alpha (.pair (factKeyF cs) (.prim "id"))) (.sel 2)))

/-- Each row with each fact whose key is the row's, row by row: a row's facts are those its key looks up in the facts'
index (theta:at_key), in their order. -/
def pairsKeyedF (cs : List Chk) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.prim "distl") (.pair (.sel 1)
      (.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2)))))))
    (.comp (.prim "distr") (.pair (.sel 1) (factIndexF cs))))

/-- A said leg's pairs, on its rows and facts. Where the leg compares a fact with no column of the row, each row is
paired with every fact. Otherwise each row is paired with the facts its key looks up (pairsKeyedF), or, for keyedMin
rows or fewer, with every fact whose key is some row's (keyedF). -/
def legPairsF (cs : List Chk) : Form :=
  match keyIdx 0 cs with
  | [] => pairs2F (.sel 1) (.sel 2)
  | _ :: _ => .cond byKeyF (pairsKeyedF cs) (pairs2F (.sel 1) (keyedF cs (.sel 2)))

/-- A leg's rows, and the facts of its type that can pass its test with some row (factOkF): the facts are tested once
for the checks that read no row, a value or another field of the same fact. The facts of the leg's type are what the
reader rd answers of the population. -/
def legOnF (ft : String) (n : Nat) (cs : List Chk) (rd : String → Form) : Form :=
  .pair (.sel 1) (.comp (.filter (factOkF n cs)) (.comp (rd ft) (.sel 2)))

/-- A said leg: each row paired with the facts of the leg's type it may match (legPairsF), the pairs kept where the
test holds, each made the row after (evF_legPos). A fact no row can match is paired with none, so a join costs the
facts of the leg's type and the pairs that share a key rather than every row with every fact. -/
def legPosF (ft : String) (n : Nat) (cs : List Chk) (S : List Src) (rd : String → Form := rowsF) : Form :=
  .comp (.alpha (projF S)) (.comp (.filter (testF n cs)) (.comp (legPairsF cs) (legOnF ft n cs rd)))

/-- A test where a leg's rows are said to match, and its denial where they are denied. -/
def keepTest (said : Bool) (f : Form) : Form := if said then f else .comp (.prim "not") f

/-- The rows whose key is, or is not, a key of some fact, on a leg's rows and facts: the facts' keys are formed once,
and each row asks whether its own is among them. -/
def keepMemberF (said : Bool) (cs : List Chk) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (keepTest said (.comp (.prim "member")
      (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair (.sel 1) (.comp (.alpha (factKeyF cs)) (.sel 2)))))

/-- The same rows, each row's key looked up in the facts' index (theta:has_key). -/
def keepKeyedF (said : Bool) (cs : List Chk) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (keepTest said (.comp (.prim "theta:has_key")
      (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair (.sel 1) (factIndexF cs))))

/-- The rows whose key is, or is not, some fact's: past keyedMin rows each row's key is looked up by key, where the
leg compares the fact with a column of the row (evF_keepF). -/
def keepF (said : Bool) (cs : List Chk) : Form :=
  match keyIdx 0 cs with
  | [] => keepMemberF said cs
  | _ :: _ => .cond byKeyF (keepKeyedF said cs) (keepMemberF said cs)

/-- A denied leg: the rows whose key is no key of a fact of the leg's type that can pass its test. A fact passes the
test with a row exactly where it can pass it with some row and its key is the row's (chksOk_split), so these are the
rows no fact passes the test with (evF_legNeg). -/
def legNegF (ft : String) (n : Nat) (cs : List Chk) (rd : String → Form := rowsF) : Form :=
  .comp (keepF false cs) (legOnF ft n cs rd)

/-- A said leg that binds no variable the rows lack: the rows whose key is the key of a fact of the leg's type that
can pass its test, each kept once. Such a fact names no value the row does not, so a row some fact matches is the row
after (evF_legSemi). -/
def legSemiF (ft : String) (n : Nat) (cs : List Chk) (rd : String → Form := rowsF) : Form :=
  .comp (keepF true cs) (legOnF ft n cs rd)

/-- The values of a row's key. -/
def rowKey (cs : List Chk) (r : List String) : List String := (keyIdx 0 cs).map fun p => r.getD p.2 ""

/-- The values of a fact's key. -/
def factKey (cs : List Chk) (v : List String) : List String := (keyIdx 0 cs).map fun p => v.getD p.1 ""

/-- Whether keyedF keeps a fact: the leg compares it with no column of the row, or its key is some row's. -/
def keyedB (cs : List Chk) (rows : List (List String)) (v : List String) : Bool :=
  (keyIdx 0 cs).isEmpty || rows.any fun r => factKey cs v == rowKey cs r

/-- Whether a fact can pass a leg's test with some row. -/
def factOk (n : Nat) (cs : List Chk) (v : List String) : Bool :=
  decide (v.length = n) && chksOk [] v 0 (cs.map dropRow)

theorem filter_pr (test : Form) (g : List String → List String → Bool) :
    ∀ (L : List (List String × List String)), (∀ x ∈ L, evF test (pr x.1 x.2) = some (tv (g x.1 x.2))) →
      evF (.filter test) (.q (L.map fun x => pr x.1 x.2)) =
        some (.q ((L.filter fun x => g x.1 x.2).map fun x => pr x.1 x.2))
  | L, h => by
    rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [h x hx]; rfl)]
    rw [List.filter_map]
    congr 2
    congr 1
    apply List.filter_congr
    intro x hx
    simp [Function.comp_def, h x hx, holds_tv]

theorem alpha_filtered (proj : Form) (g : List String → List String → Option (List String)) :
    ∀ (L : List (List String × List String)),
      (∀ x ∈ L, ∀ w, g x.1 x.2 = some w → evF proj (pr x.1 x.2) = some (row w)) →
      ((L.filter fun x => (g x.1 x.2).isSome).map fun x => pr x.1 x.2).mapM (evF proj) =
        some ((L.filterMap fun x => g x.1 x.2).map row)
  | [], _ => rfl
  | x :: L, h => by
    have ih := alpha_filtered proj g L (fun y hy => h y (by simp [hy]))
    cases hg : g x.1 x.2 with
    | none => simp [List.filter_cons, hg, ih]
    | some w => simp [List.filter_cons, hg, List.mapM_cons, h x (by simp) w hg, ih]

/-- A fact passes a leg's checks with a row where it passes those that read no row and agrees with the row at every
position the others name. -/
theorem chksOk_split (r v : List String) : ∀ (j : Nat) (cs : List Chk),
    chksOk r v j cs = (chksOk [] v j (cs.map dropRow) && (keyIdx j cs).all fun p => r[p.2]? == v[p.1]?)
  | j, [] => by simp [chksOk, keyIdx]
  | j, c :: cs => by
    have ih := chksOk_split r v (j + 1) cs
    cases c with
    | val x => simp only [chksOk, List.map_cons, dropRow, keyIdx, chkB, ih, Bool.and_assoc]
    | src s =>
      cases s with
      | row k =>
        simp only [chksOk, List.map_cons, dropRow, keyIdx, chkB, srcVal, List.all_cons, ih, Bool.true_and]
        exact Bool.and_left_comm _ _ _
      | fld j' => simp only [chksOk, List.map_cons, dropRow, keyIdx, chkB, srcVal, ih, Bool.and_assoc]
    | fresh => simp only [chksOk, List.map_cons, dropRow, keyIdx, chkB, ih, Bool.true_and]

/-- Agreement at every such position, where the row and the fact have them, is equality of their keys. -/
theorem all_key (r v : List String) :
    ∀ (L : List (Nat × Nat)), (∀ p ∈ L, p.2 < r.length) → (∀ p ∈ L, p.1 < v.length) →
    (L.all fun p => r[p.2]? == v[p.1]?) = decide (L.map (fun p => r.getD p.2 "") = L.map (fun p => v.getD p.1 ""))
  | [], _, _ => rfl
  | p :: L, hr, hv => by
    have ih := all_key r v L (fun q hq => hr q (by simp [hq])) (fun q hq => hv q (by simp [hq]))
    have h2 : p.2 < r.length := hr p (by simp)
    have h1 : p.1 < v.length := hv p (by simp)
    simp only [List.all_cons, ih, List.map_cons, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1,
      List.getD_eq_getElem?_getD, Option.getD_some, List.cons.injEq]
    by_cases h : r[p.2] = v[p.1] <;> simp [h]

/-- Each position a key names is one of the leg's, and its column is one a check names. -/
theorem keyIdx_mem : ∀ (j : Nat) (cs : List Chk) (p : Nat × Nat), p ∈ keyIdx j cs →
    p.1 < j + cs.length ∧ Chk.src (.row p.2) ∈ cs
  | _, [], p, h => by simp [keyIdx] at h
  | j, c :: cs, p, h => by
    cases c with
    | val x =>
      have := keyIdx_mem (j + 1) cs p (by simpa [keyIdx] using h)
      exact ⟨by simp; omega, by simp [this.2]⟩
    | src s =>
      cases s with
      | row k =>
        simp only [keyIdx, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by simp, by simp⟩
        · have := keyIdx_mem (j + 1) cs p h
          exact ⟨by simp; omega, by simp [this.2]⟩
      | fld j' =>
        have := keyIdx_mem (j + 1) cs p (by simpa [keyIdx] using h)
        exact ⟨by simp; omega, by simp [this.2]⟩
    | fresh =>
      have := keyIdx_mem (j + 1) cs p (by simpa [keyIdx] using h)
      exact ⟨by simp; omega, by simp [this.2]⟩

theorem mapM_map' {α β γ : Type} (g : α → β) (f : β → Option γ) :
    ∀ L : List α, (L.map g).mapM f = L.mapM (f ∘ g)
  | [] => rfl
  | x :: L => by simp [List.mapM_cons, mapM_map' g f L]

/-- Selectors listed: the values at their positions, where the row has them. -/
theorem evF_selsF (x : List String) (sel : Nat × Nat → Nat) (L : List (Nat × Nat))
    (h : ∀ p ∈ L, sel p < x.length) :
    evF (listF (L.map fun p => .sel (sel p + 1))) (row x) = some (row (L.map fun p => x.getD (sel p) "")) := by
  rw [evF_listF, mapM_map', mapM_some _ (fun p => Obj.a (x.getD (sel p) "")) L (by
    intro p hp
    simp only [Function.comp_def, sel_row, List.getElem?_eq_getElem (h p hp), Option.map_some,
      List.getD_eq_getElem?_getD, Option.getD_some])]
  simp [row]

/-- The fact test answers whether a fact can pass the leg's test with some row. -/
theorem evF_factOkF (n : Nat) (cs : List Chk) (v : List String) (hn : cs.length = n)
    (hf : ∀ c ∈ cs, ∀ j, c = .src (.fld j) → j < n) :
    evF (factOkF n cs) (row v) = some (tv (factOk n cs v)) := by
  have hp : evF (.pair (.const (.q [])) (.prim "id")) (row v) = some (pr [] v) := by
    simp [evF_pair, evF_const, evF_prim, prim_id, pr, row]
  rw [factOkF, evF_comp, hp, Option.bind_some, evF_testF [] v n _ (by simp [hn])]
  · rfl
  · intro hv c hc s hcs
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    cases c0 with
    | val x => cases hcs
    | src s0 =>
      cases s0 with
      | row k => cases hcs
      | fld j =>
        simp only [dropRow, Chk.src.injEq] at hcs
        subst hcs
        simp [srcVal, List.getElem?_eq_getElem (show j < v.length by rw [hv]; exact hf _ hc0 j rfl)]
    | fresh => cases hcs

/-- A row and a fact of the leg's arity match where every check holds. -/
theorem rowMatch_isSome (B : List Nat) (l : Leg) (r v : List String) (hr : r.length = B.length) :
    (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome =
      (decide (v.length = l.args.length) && chksOk r v 0 (planLeg B l).1) := by
  obtain ⟨_, h2, _⟩ := planLeg_scoped B l
  unfold rowMatch
  by_cases hv : v.length = l.args.length
  · have hm : ((planLeg B l).2.2.mapM (srcVal r v)).isSome :=
      mapM_isSome _ _ (fun s hs => srcVal_some (by rw [hr, hv]; exact h2 s hs))
    by_cases hc : chksOk r v 0 (planLeg B l).1 = true
    · simp [hv, hc, hm]
    · simp [hv, hc]
  · simp [hv]

/-- The facts of a type that can pass a leg's test with some row, each a row. -/
theorem evF_factsOk_st {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (ft : String) (n : Nat)
    (cs : List Chk) (rows : List (List String)) (hn : cs.length = n) (hf : ∀ c ∈ cs, ∀ j, c = .src (.fld j) → j < n) :
    evF (.comp (.filter (factOkF n cs)) (.comp (rd ft) (.sel 2))) (stX rows X) =
      some (.q (((ofType P ft).filter (factOk n cs)).map row)) := by
  rw [evF_comp, evF_comp, stX, sel2, Option.bind_some, hX, Option.bind_some,
    evF_filter _ _ (by
      intro y hy; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      rw [evF_factOkF _ _ v hn hf]; rfl), List.filter_map]
  congr 3
  apply List.filter_congr
  intro v _
  simp only [Function.comp_def, evF_factOkF _ _ v hn hf, holds_tv]

/-- Filtering a list by a test every element some map keeps passes leaves what the map keeps. -/
theorem filterMap_filter_of {α β : Type} (p : α → Bool) (g : α → Option β) :
    ∀ L : List α, (∀ x ∈ L, (g x).isSome → p x = true) → (L.filter p).filterMap g = L.filterMap g
  | [], _ => rfl
  | x :: L, h => by
    have ih := filterMap_filter_of p g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · simp [List.filter_cons, hp, List.filterMap_cons, ih]
    · have hg : g x = none := by
        cases hgx : g x with
        | none => rfl
        | some _ => exact absurd (h x (by simp) (by simp [hgx])) hp
      simp [List.filter_cons, hp, List.filterMap_cons, hg, ih]

/-- A fact a row matches can pass the leg's test with some row. -/
theorem factOk_of_rowMatch (B : List Nat) (l : Leg) (r v : List String) (hr : r.length = B.length)
    (h : (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome) :
    factOk l.args.length (planLeg B l).1 v = true := by
  rw [rowMatch_isSome B l r v hr, chksOk_split r v 0] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [factOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1, h.2.1⟩

/-- A row and a fact it matches have one key. -/
theorem rowKey_of_rowMatch (B : List Nat) (l : Leg) (r v : List String) (hr : r.length = B.length)
    (h : (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome) :
    factKey (planLeg B l).1 v = rowKey (planLeg B l).1 r := by
  obtain ⟨hsc, _, _⟩ := planLeg_scoped B l
  have hcs : (planLeg B l).1.length = l.args.length := by simp [planLeg, planArgs_len]
  have hk1 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.1 < l.args.length := fun p hp => by
    have := (keyIdx_mem 0 _ p hp).1; omega
  have hk2 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.2 < B.length := fun p hp =>
    hsc _ (keyIdx_mem 0 _ p hp).2 (.row p.2) rfl
  rw [rowMatch_isSome B l r v hr, chksOk_split r v 0] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, _, hall⟩ := h
  rw [all_key r v _ (fun p hp => by rw [hr]; exact hk2 p hp) (fun p hp => by rw [hv]; exact hk1 p hp)] at hall
  simp only [decide_eq_true_eq] at hall
  simp only [rowKey, factKey]
  exact hall.symm

/-- keyedF keeps the facts keyedB keeps, in order. -/
theorem evF_keyedF (cs : List Chk) (facts : Form) (rows Q : List (List String)) (X : Obj)
    (hf : evF facts (stX rows X) = some (.q (Q.map row)))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    evF (keyedF cs facts) (stX rows X) = some (.q ((Q.filter (keyedB cs rows)).map row)) := by
  unfold keyedF keyedB
  split
  · rename_i hk
    simp only [hk, List.isEmpty_nil, Bool.true_or, hf]
    rw [(List.filter_eq_self (p := fun _ => true)).mpr (fun _ _ => rfl)]
  · rename_i hk
    simp only [hk, List.isEmpty_cons, Bool.false_or]
    have hrk : evF (.comp (.alpha (rowKeyF cs)) (.sel 1)) (stX rows X) =
        some (.q (rows.map fun r => row (rowKey cs r))) := by
      rw [evF_comp, stX, sel1, Option.bind_some, evF_alpha, mapM_map', mapM_some _ (fun r => row (rowKey cs r)) _ (by
        intro r hrm
        simp only [Function.comp_def, rowKeyF, rowKey]
        exact evF_selsF r (fun p => p.2) _ (hr r hrm))]
      rfl
    have hmem : ∀ (x : Obj) (ys : List Obj), prim "member" (.q [x, .q ys]) = some (tv (ys.any (Obj.beq x))) :=
      fun x ys => by simp [prim]
    have hpred : ∀ v ∈ Q, evF (.comp (.prim "member") (.pair (.comp (factKeyF cs) (.sel 1)) (.sel 2)))
        (.q [row v, .q (rows.map fun r => row (rowKey cs r))]) =
        some (tv (rows.any fun r => factKey cs v == rowKey cs r)) := by
      intro v hvm
      have hfk : evF (factKeyF cs) (row v) = some (row (factKey cs v)) := by
        simp only [factKeyF, factKey]
        exact evF_selsF v (fun p => p.1) _ (hv v hvm)
      rw [evF_comp, evF_pair, evF_comp, sel1, Option.bind_some, hfk, Option.bind_some, sel2, Option.bind_some,
        Option.bind_some, evF_prim, hmem, List.any_map]
      congr 3
      funext r
      simp only [Function.comp_def, beq_rows]
    rw [evF_comp, evF_comp, evF_comp, evF_pair, hf, Option.bind_some, hrk, Option.bind_some, Option.bind_some,
      evF_prim, prim_distr, Option.bind_some, List.map_map]
    rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hy
      rw [Function.comp_apply, hpred v hvm]; rfl)]
    rw [Option.bind_some, evF_alpha, List.filter_map,
      mapM_some (evF (.sel 1)) (fun o => match o with | .q (x :: _) => x | o => o) _ (by
        intro y hy
        simp only [List.mem_map, List.mem_filter] at hy
        obtain ⟨v, _, rfl⟩ := hy
        rfl)]
    simp only [Option.map_some, List.map_map]
    congr 2
    congr 1
    apply List.filter_congr
    intro v hvm
    simp only [Function.comp_def, hpred v hvm, holds_tv]

/-! ### Looking a leg's facts up by key -/

theorem evF_rowKeyF (cs : List Chk) (r : List String) (h : ∀ p ∈ keyIdx 0 cs, p.2 < r.length) :
    evF (rowKeyF cs) (row r) = some (row (rowKey cs r)) := by
  simp only [rowKeyF, rowKey]
  exact evF_selsF r (fun p => p.2) _ h

theorem evF_factKeyF (cs : List Chk) (v : List String) (h : ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    evF (factKeyF cs) (row v) = some (row (factKey cs v)) := by
  simp only [factKeyF, factKey]
  exact evF_selsF v (fun p => p.1) _ h

theorem prim_atKey (x : Obj) : prim "theta:at_key" x = atKeyP x := by cases x <;> simp [prim]

theorem prim_hasKey (x : Obj) : prim "theta:has_key" x = hasKeyP x := by cases x <;> simp [prim]

/-- Two keys are equal either way round. -/
theorem beq_swap (a b : List String) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · have h1 : (a == b) = false := by simpa using h
    have h2 : (b == a) = false := by simpa using Ne.symm h
    rw [h1, h2]

/-- Whether a leg looks its facts up by key, on its rows and facts. -/
theorem evF_byKeyF (rows Q : List (List String)) :
    evF byKeyF (stX rows (.q (Q.map row))) =
      some (tv (decide (keyedMin < rows.length) && decide (Q.length < 2 ^ 62))) := by
  have hl : ∀ xs : List Obj, prim "length" (.q xs) = some (.n xs.length) := fun _ => rfl
  apply Compare.evF_andF
  · simp [Compare.gtF, evF_comp, evF_pair, stX, sel1, evF_const, evF_prim, hl, prim_gt_n]
  · simp [Compare.gtF, evF_comp, evF_pair, stX, sel2, evF_const, evF_prim, hl, prim_gt_n]

/-- A fact as its key and itself. -/
def keyEnt (cs : List Chk) (v : List String) : Obj := .q [row (factKey cs v), row v]

/-- A leg's facts indexed by key: theta:keyed applied to each fact as its key and itself. -/
theorem evF_factIndexF (cs : List Chk) (rows Q : List (List String))
    (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    evF (factIndexF cs) (stX rows (.q (Q.map row))) = keyedP (.q [.n 1, .q (Q.map (keyEnt cs))]) := by
  have hm : (Q.map row).mapM (evF (.pair (factKeyF cs) (.prim "id"))) = some (Q.map (keyEnt cs)) := by
    rw [mapM_map', mapM_some _ (keyEnt cs) Q (fun v hvm => by
      simp only [Function.comp_def, evF_pair, evF_factKeyF cs v (hv v hvm), evF_prim, prim_id, Option.bind_some]
      rfl)]
  simp only [factIndexF, evF_comp, evF_pair, evF_const, stX, sel2, Option.bind_some, evF_alpha, hm, Option.map_some]
  rfl

/-- Each row with each fact whose key is the row's, row by row, each row's facts in their order: theta:at_key
answers the facts whose key is the one it is given, in the order they were indexed (Keyed.keyed_find). -/
theorem evF_pairsKeyedF (cs : List Chk) (rows Q : List (List String))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length)
    (hn : Q.length < 2 ^ 62) :
    evF (pairsKeyedF cs) (stX rows (.q (Q.map row))) =
      some (.q ((rows.flatMap fun r => (Q.filter fun v => factKey cs v == rowKey cs r).map fun v => (r, v)).map
        fun x => pr x.1 x.2)) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (Q.map (keyEnt cs))
    (fun e he => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩) (by simpa using hn)
  have hidx : evF (factIndexF cs) (stX rows (.q (Q.map row))) = some ix := by rw [evF_factIndexF cs rows Q hv, hix]
  have hrow : ∀ r ∈ rows, evF (.comp (.prim "distl") (.pair (.sel 1)
      (.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2))))))
        (.q [row r, ix]) = some (.q ((Q.filter fun v => factKey cs v == rowKey cs r).map fun v => pr r v)) := by
    intro r hrm
    have hat : prim "theta:at_key" (.q [row (rowKey cs r), ix]) =
        some (.q ((Q.filter fun v => factKey cs v == rowKey cs r).map (keyEnt cs))) := by
      rw [prim_atKey, (hk _).1, List.filter_map]
      have hf : ((fun e => Obj.beq (Keyed.headO e) (row (rowKey cs r))) ∘ keyEnt cs) =
          fun v => factKey cs v == rowKey cs r := by
        funext v
        simp only [Function.comp_def, keyEnt, Keyed.headO, beq_rows]
      rw [hf]
    have hs : ((Q.filter fun v => factKey cs v == rowKey cs r).map (keyEnt cs)).mapM (evF (.sel 2)) =
        some ((Q.filter fun v => factKey cs v == rowKey cs r).map row) := by
      rw [mapM_map', mapM_some _ row _ (by intro v _; rfl)]
    simp only [evF_comp, evF_pair, sel1, evF_rowKeyF cs r (hr r hrm), sel2, Option.bind_some, evF_prim, hat,
      evF_alpha, hs, Option.map_some, prim_distl, List.map_map]
    rfl
  rw [pairsKeyedF, evF_comp, evF_comp, evF_comp, evF_pair, stX, sel1, Option.bind_some, ← stX, hidx,
    Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some, evF_alpha, List.map_map, mapM_map',
    mapM_some _ (fun r => Obj.q ((Q.filter fun v => factKey cs v == rowKey cs r).map fun v => pr r v)) rows
      (by intro r hrm; exact hrow r hrm),
    Option.map_some, Option.bind_some, evF_prim,
    show (rows.map fun r => Obj.q ((Q.filter fun v => factKey cs v == rowKey cs r).map fun v => pr r v)) =
      (rows.map fun r => (Q.filter fun v => factKey cs v == rowKey cs r).map fun v => pr r v).map Obj.q by
        rw [List.map_map]; rfl,
    prim_concat]
  simp only [List.map_flatMap, List.map_map]
  rfl

/-- A leg's test where its rows are said to match answers what the match does, and where they are denied its
denial. -/
theorem evF_keepTest (said : Bool) (f : Form) (y : Obj) (b : Bool) (h : evF f y = some (tv b)) :
    evF (keepTest said f) y = some (tv (b == said)) := by
  cases said <;> cases b <;> simp [keepTest, evF_comp, h, evF_prim, prim_not]

/-- The rows whose key is, or is not, some fact's: each row's key asked for among the facts' keys. -/
theorem evF_keepMemberF (said : Bool) (cs : List Chk) (rows Q : List (List String))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    evF (keepMemberF said cs) (stX rows (.q (Q.map row))) =
      some (.q ((rows.filter fun r => (Q.any fun v => rowKey cs r == factKey cs v) == said).map row)) := by
  have hkeys : evF (.comp (.alpha (factKeyF cs)) (.sel 2)) (stX rows (.q (Q.map row))) =
      some (.q (Q.map fun v => row (factKey cs v))) := by
    rw [evF_comp, stX, sel2, Option.bind_some, evF_alpha, mapM_map',
      mapM_some _ (fun v => row (factKey cs v)) Q (by intro v hvm; exact evF_factKeyF cs v (hv v hvm))]
    rfl
  have hpred : ∀ r ∈ rows, evF (keepTest said (.comp (.prim "member") (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2))))
      (.q [row r, .q (Q.map fun v => row (factKey cs v))]) =
        some (tv ((Q.any fun v => rowKey cs r == factKey cs v) == said)) := by
    intro r hrm
    apply evF_keepTest
    simp only [evF_comp, evF_pair, sel1, evF_rowKeyF cs r (hr r hrm), sel2, Option.bind_some, evF_prim]
    simp [prim, List.any_map, Function.comp_def, beq_rows]
  rw [keepMemberF, evF_comp, evF_comp, evF_comp, evF_pair, stX, sel1, Option.bind_some, ← stX, hkeys,
    Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some]
  rw [evF_filter _ _ (by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨_, ⟨r, hrm, rfl⟩, rfl⟩ := hy
    rw [hpred r hrm]; rfl)]
  rw [Option.bind_some, evF_alpha, List.map_map, List.filter_map,
    mapM_some (evF (.sel 1)) (fun o => match o with | .q (x :: _) => x | o => o) _ (by
      intro y hy
      simp only [List.mem_map, List.mem_filter] at hy
      obtain ⟨r, _, rfl⟩ := hy
      rfl)]
  simp only [Option.map_some, List.map_map]
  congr 2
  congr 1
  apply List.filter_congr
  intro r hrm
  simp only [Function.comp_def, hpred r hrm, holds_tv]

/-- The same rows, each row's key looked up in the facts' index: theta:has_key answers whether some fact's key is the
one it is given (Keyed.keyed_find). -/
theorem evF_keepKeyedF (said : Bool) (cs : List Chk) (rows Q : List (List String))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length)
    (hn : Q.length < 2 ^ 62) :
    evF (keepKeyedF said cs) (stX rows (.q (Q.map row))) =
      some (.q ((rows.filter fun r => (Q.any fun v => rowKey cs r == factKey cs v) == said).map row)) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (Q.map (keyEnt cs))
    (fun e he => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩) (by simpa using hn)
  have hidx : evF (factIndexF cs) (stX rows (.q (Q.map row))) = some ix := by rw [evF_factIndexF cs rows Q hv, hix]
  have hpred : ∀ r ∈ rows, evF (keepTest said (.comp (.prim "theta:has_key")
      (.pair (.comp (rowKeyF cs) (.sel 1)) (.sel 2)))) (.q [row r, ix]) =
        some (tv ((Q.any fun v => rowKey cs r == factKey cs v) == said)) := by
    intro r hrm
    apply evF_keepTest
    simp only [evF_comp, evF_pair, sel1, evF_rowKeyF cs r (hr r hrm), sel2, Option.bind_some, evF_prim, prim_hasKey,
      (hk _).2, List.any_map]
    congr 3
    funext v
    simp only [Function.comp_def, keyEnt, Keyed.headO, beq_rows]
    exact beq_swap _ _
  rw [keepKeyedF, evF_comp, evF_comp, evF_comp, evF_pair, stX, sel1, Option.bind_some, ← stX, hidx,
    Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some]
  rw [evF_filter _ _ (by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨_, ⟨r, hrm, rfl⟩, rfl⟩ := hy
    rw [hpred r hrm]; rfl)]
  rw [Option.bind_some, evF_alpha, List.map_map, List.filter_map,
    mapM_some (evF (.sel 1)) (fun o => match o with | .q (x :: _) => x | o => o) _ (by
      intro y hy
      simp only [List.mem_map, List.mem_filter] at hy
      obtain ⟨r, _, rfl⟩ := hy
      rfl)]
  simp only [Option.map_some, List.map_map]
  congr 2
  congr 1
  apply List.filter_congr
  intro r hrm
  simp only [Function.comp_def, hpred r hrm, holds_tv]

/-- The rows whose key is, or is not, some fact's, looked up by key or asked for among the facts' keys. -/
theorem evF_keepF (said : Bool) (cs : List Chk) (rows Q : List (List String))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    evF (keepF said cs) (stX rows (.q (Q.map row))) =
      some (.q ((rows.filter fun r => (Q.any fun v => rowKey cs r == factKey cs v) == said).map row)) := by
  unfold keepF
  split
  · exact evF_keepMemberF said cs rows Q hr hv
  · rw [Compare.evF_cond_tv (evF_byKeyF rows Q)]
    cases hb : (decide (keyedMin < rows.length) && decide (Q.length < 2 ^ 62))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact evF_keepMemberF said cs rows Q hr hv
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact evF_keepKeyedF said cs rows Q hr hv hb.2

/-- A said leg's pairs: each row with the facts it may match, a sublist of the facts that keeps every fact whose key
is the row's. -/
theorem evF_legPairsF (cs : List Chk) (rows Q : List (List String))
    (hr : ∀ r ∈ rows, ∀ p ∈ keyIdx 0 cs, p.2 < r.length) (hv : ∀ v ∈ Q, ∀ p ∈ keyIdx 0 cs, p.1 < v.length) :
    ∃ S : List String → List String → Bool, (∀ r ∈ rows, ∀ v, factKey cs v = rowKey cs r → S r v = true) ∧
      evF (legPairsF cs) (stX rows (.q (Q.map row))) =
        some (.q ((rows.flatMap fun r => (Q.filter (S r)).map fun v => (r, v)).map fun x => pr x.1 x.2)) := by
  unfold legPairsF
  split
  · refine ⟨fun _ _ => true, fun _ _ _ _ => rfl, ?_⟩
    have hQ : Q.filter (fun _ => true) = Q := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [pairs2_correct _ _ _ (rows.map row) (Q.map row) rfl rfl]
    simp [hQ, List.flatMap_map, List.map_flatMap, pr, Function.comp_def]
  · rw [Compare.evF_cond_tv (evF_byKeyF rows Q)]
    cases hb : (decide (keyedMin < rows.length) && decide (Q.length < 2 ^ 62))
    · refine ⟨fun _ v => keyedB cs rows v, fun r hrm v hk => ?_, ?_⟩
      · simp only [keyedB, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨r, hrm, by rw [hk]; exact beq_self_eq_true _⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [pairs2_correct _ _ _ (rows.map row) ((Q.filter (keyedB cs rows)).map row) rfl
          (evF_keyedF cs (.sel 2) rows Q (.q (Q.map row)) rfl hr hv)]
        simp [List.flatMap_map, List.map_flatMap, pr, Function.comp_def]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨fun r v => factKey cs v == rowKey cs r, fun r _ v hk => by simp [hk], ?_⟩
      simp only [↓reduceIte]
      exact evF_pairsKeyedF cs rows Q hr hv hb.2

/-- A leg's rows, and the facts of its type that can pass its test with some row. -/
theorem evF_legOnF {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (ft : String) (n : Nat)
    (cs : List Chk) (rows : List (List String)) (hn : cs.length = n) (hf : ∀ c ∈ cs, ∀ j, c = .src (.fld j) → j < n) :
    evF (legOnF ft n cs rd) (stX rows X) = some (stX rows (.q (((ofType P ft).filter (factOk n cs)).map row))) := by
  rw [legOnF, evF_pair, evF_factsOk_st hX ft n cs rows hn hf]
  rfl

theorem any_filter_beq {α : Type} (p : α → Bool) (f : α → List String) (a : List String) : ∀ L : List α,
    ((L.filter p).any fun v => a == f v) = L.any (fun v => p v && decide (a = f v))
  | [] => rfl
  | x :: L => by
    have ih := any_filter_beq p f a L
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_and,
        Bool.false_or]
      exact ih
    · simp only [List.filter_cons, hp, ↓reduceIte, List.any_cons, Bool.true_and, ih]
      congr 1
      by_cases h : a = f x <;> simp [h]

/-- Some fact that can pass a leg's test with some row has a row's key exactly where some fact matches the row. -/
theorem keyMatch_any {P : List Fact} (B : List Nat) (l : Leg) (r : List String) (hr : r.length = B.length) :
    (((ofType P l.ft).filter (factOk l.args.length (planLeg B l).1)).any fun v =>
      rowKey (planLeg B l).1 r == factKey (planLeg B l).1 v) =
      (ofType P l.ft).any fun v => (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome := by
  obtain ⟨hsc, _, _⟩ := planLeg_scoped B l
  have hcs : (planLeg B l).1.length = l.args.length := by simp [planLeg, planArgs_len]
  have hk1 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.1 < l.args.length := fun p hp => by
    have := (keyIdx_mem 0 _ p hp).1; omega
  have hk2 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.2 < B.length := fun p hp =>
    hsc _ (keyIdx_mem 0 _ p hp).2 (.row p.2) rfl
  rw [any_filter_beq]
  congr 1
  funext v
  rw [rowMatch_isSome B l r v hr, chksOk_split r v 0]
  by_cases hv : v.length = l.args.length
  · rw [all_key r v _ (fun p hp => by rw [hr]; exact hk2 p hp) (fun p hp => by rw [hv]; exact hk1 p hp)]
    simp only [factOk, hv, decide_true, Bool.true_and, rowKey, factKey]
    congr
  · simp [factOk, hv]

/-- No member is matched exactly where every member is unmatched. -/
theorem any_isSome_beq_false {α β : Type} (q : α → Option β) : ∀ L : List α,
    ((L.any fun v => (q v).isSome) == false) = L.all fun v => (q v).isNone
  | [] => rfl
  | x :: L => by
    have ih := any_isSome_beq_false q L
    cases h : q x with
    | none => simpa [List.any_cons, List.all_cons, h] using ih
    | some _ => simp [List.any_cons, List.all_cons, h]

/-- A denied leg's form keeps the rows no fact of its type matches. -/
theorem evF_legNeg {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (B : List Nat) (l : Leg)
    (rows : List (List String)) (hr : ∀ r ∈ rows, r.length = B.length) :
    evF (legNegF l.ft l.args.length (planLeg B l).1 rd) (stX rows X) =
      some (.q ((rows.filter fun r => (ofType P l.ft).all fun v =>
        (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isNone).map row)) := by
  obtain ⟨hsc, _, _⟩ := planLeg_scoped B l
  have hcs : (planLeg B l).1.length = l.args.length := by simp [planLeg, planArgs_len]
  have hk1 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.1 < l.args.length := fun p hp => by
    have := (keyIdx_mem 0 _ p hp).1; omega
  have hk2 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.2 < B.length := fun p hp =>
    hsc _ (keyIdx_mem 0 _ p hp).2 (.row p.2) rfl
  have hfld : ∀ c ∈ (planLeg B l).1, ∀ j, c = .src (.fld j) → j < l.args.length :=
    fun c hc j hj => hsc c hc (.fld j) hj
  rw [legNegF, evF_comp, evF_legOnF hX _ _ _ rows hcs hfld, Option.bind_some,
    evF_keepF false _ rows _ (fun r hrm p hp => by rw [hr r hrm]; exact hk2 p hp) (fun v hv p hp => by
      have hlen : v.length = l.args.length := by
        simp only [List.mem_filter, factOk, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1
      rw [hlen]; exact hk1 p hp)]
  congr 3
  apply List.filter_congr
  intro r hrm
  rw [keyMatch_any B l r (hr r hrm)]
  exact any_isSome_beq_false _ _

/-- A said leg that binds no variable the rows lack keeps exactly the rows some fact of its type matches, each once. -/
theorem evF_legSemi {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (B : List Nat) (l : Leg)
    (rows : List (List String)) (hr : ∀ r ∈ rows, r.length = B.length) :
    evF (legSemiF l.ft l.args.length (planLeg B l).1 rd) (stX rows X) =
      some (.q ((rows.filter fun r => (ofType P l.ft).any fun v =>
        (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome).map row)) := by
  obtain ⟨hsc, _, _⟩ := planLeg_scoped B l
  have hcs : (planLeg B l).1.length = l.args.length := by simp [planLeg, planArgs_len]
  have hk1 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.1 < l.args.length := fun p hp => by
    have := (keyIdx_mem 0 _ p hp).1; omega
  have hk2 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.2 < B.length := fun p hp =>
    hsc _ (keyIdx_mem 0 _ p hp).2 (.row p.2) rfl
  have hfld : ∀ c ∈ (planLeg B l).1, ∀ j, c = .src (.fld j) → j < l.args.length :=
    fun c hc j hj => hsc c hc (.fld j) hj
  rw [legSemiF, evF_comp, evF_legOnF hX _ _ _ rows hcs hfld, Option.bind_some,
    evF_keepF true _ rows _ (fun r hrm p hp => by rw [hr r hrm]; exact hk2 p hp) (fun v hv p hp => by
      have hlen : v.length = l.args.length := by
        simp only [List.mem_filter, factOk, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1
      rw [hlen]; exact hk1 p hp)]
  congr 3
  apply List.filter_congr
  intro r hrm
  rw [keyMatch_any B l r (hr r hrm)]
  simp

/-- A said leg's form joins each row with each fact of its type the row matches: the facts it drops before pairing are
facts no row matches (factOk_of_rowMatch, rowKey_of_rowMatch). -/
theorem evF_legPos {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (B : List Nat) (l : Leg)
    (rows : List (List String)) (hr : ∀ r ∈ rows, r.length = B.length) :
    evF (legPosF l.ft l.args.length (planLeg B l).1 (planLeg B l).2.2 rd) (stX rows X) =
      some (.q ((rows.flatMap fun r => (ofType P l.ft).filterMap
        (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r)).map row)) := by
  obtain ⟨hsc, _, _⟩ := planLeg_scoped B l
  have hcs : (planLeg B l).1.length = l.args.length := by simp [planLeg, planArgs_len]
  have hfld : ∀ c ∈ (planLeg B l).1, ∀ j, c = .src (.fld j) → j < l.args.length :=
    fun c hc j hj => hsc c hc (.fld j) hj
  have hk1 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.1 < l.args.length := fun p hp => by
    have := (keyIdx_mem 0 _ p hp).1; omega
  have hk2 : ∀ p ∈ keyIdx 0 (planLeg B l).1, p.2 < B.length := fun p hp =>
    hsc _ (keyIdx_mem 0 _ p hp).2 (.row p.2) rfl
  let g := fun r v => rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v
  obtain ⟨S, hS, hpairs⟩ := evF_legPairsF (planLeg B l).1 rows
    ((ofType P l.ft).filter (factOk l.args.length (planLeg B l).1))
    (fun r hrm p hp => by rw [hr r hrm]; exact hk2 p hp)
    (fun v hv p hp => by
      have hlen : v.length = l.args.length := by
        simp only [List.mem_filter, factOk, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1
      rw [hlen]; exact hk1 p hp)
  have hL : ∀ x ∈ rows.flatMap (fun r => (((ofType P l.ft).filter (factOk l.args.length (planLeg B l).1)).filter
      (S r)).map fun v => (r, v)), x.1.length = B.length := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨r, hr', v, _, rfl⟩ := hx
    exact hr r hr'
  rw [legPosF, evF_comp, evF_comp, evF_comp, evF_legOnF hX _ _ _ rows hcs hfld, Option.bind_some, hpairs,
    Option.bind_some,
    filter_pr _ (fun r v => (g r v).isSome) _ (fun x hx => evF_legTest B l x.1 x.2 (hL x hx)),
    Option.bind_some, evF_alpha, alpha_filtered (projF (planLeg B l).2.2) g _ (by
      intro x _ w hw
      rw [evF_projF]
      simp only [g, rowMatch] at hw
      split at hw
      · rw [hw]; rfl
      · cases hw)]
  simp only [Option.map_some, List.filterMap_flatMap, List.filterMap_map]
  congr 3
  apply flatMap_congr'
  intro r hrm
  rw [filterMap_filter_of _ _ _ (fun v _ h => by exact hS r hrm v (rowKey_of_rowMatch B l r v (hr r hrm) h))]
  exact filterMap_filter_of _ _ _ (fun v _ h => factOk_of_rowMatch B l r v (hr r hrm) h)

/-! ### The rule's form -/

/-- The variables bound after a leg. -/
def nextB (B : List Nat) (l : Leg) : List Nat := if l.neg then B else (planLeg B l).2.1

/-- A leg's form on the state: the rows after it, and the population carried on. A denied leg is a minus of the rows,
a said leg whose variables are bound before it a semi-join of them, and any other said leg their join with its facts. -/
def legForm (B : List Nat) (l : Leg) (rd : String → Form := rowsF) : Form :=
  .pair (if l.neg then legNegF l.ft l.args.length (planLeg B l).1 rd
    else if boundIn B l.args then legSemiF l.ft l.args.length (planLeg B l).1 rd
    else legPosF l.ft l.args.length (planLeg B l).1 (planLeg B l).2.2 rd) (.sel 2)

def legsF (B : List Nat) (legs : List Leg) (rd : String → Form := rowsF) : Form :=
  match legs with
  | [] => .prim "id"
  | l :: ls => .comp (legsF (nextB B l) ls rd) (legForm B l rd)

def legsB : List Nat → List Leg → List Nat
  | B, [] => B
  | B, l :: ls => legsB (nextB B l) ls

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {S : List α} {L : List β}, S.mapM f = some L →
    L.length = S.length
  | [], L, h => by simp at h; simp [h]
  | s :: S, L, h => by
    simp only [List.mapM_cons] at h
    cases hs : f s with
    | none => rw [hs] at h; simp at h
    | some w =>
      cases hm : S.mapM f with
      | none => rw [hs, hm] at h; simp at h
      | some ws =>
        rw [hs, hm] at h
        simp at h
        subst h
        simp [mapM_length hm]

theorem rowStep_fst (P : List Fact) (B : List Nat) (rows : List (List String)) (l : Leg) :
    (rowStep P (B, rows) l).1 = nextB B l := by
  unfold rowStep nextB; split
  · rfl
  · split <;> rfl

theorem rowStep_len (P : List Fact) (B : List Nat) (rows : List (List String)) (l : Leg)
    (hr : ∀ r ∈ rows, r.length = B.length) : ∀ r ∈ (rowStep P (B, rows) l).2, r.length = (nextB B l).length := by
  intro r hrm
  unfold rowStep nextB at *
  by_cases hn : l.neg = true
  · simp only [hn, ite_true, List.mem_filter] at hrm ⊢
    exact hr r hrm.1
  · simp only [hn, Bool.false_eq_true, ite_false] at hrm ⊢
    by_cases hb : boundIn B l.args = true
    · simp only [hb, ite_true, List.mem_filter] at hrm
      rw [planLeg_bound hb]
      exact hr r hrm.1
    · simp only [hb, Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_filterMap] at hrm
      obtain ⟨r0, _, v, _, hm⟩ := hrm
      unfold rowMatch at hm
      split at hm
      · rw [mapM_length hm, (planLeg_scoped B l).2.2]
      · cases hm

theorem evF_legForm {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (B : List Nat) (l : Leg)
    (rows : List (List String)) (hr : ∀ r ∈ rows, r.length = B.length) :
    evF (legForm B l rd) (stX rows X) = some (stX (rowStep P (B, rows) l).2 X) := by
  unfold legForm
  by_cases hn : l.neg = true
  · simp only [hn, ↓reduceIte]
    rw [evF_pair, evF_legNeg hX B l rows hr]
    simp [stX, sel2, rowStep, hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : boundIn B l.args = true
    · simp only [hb, ↓reduceIte]
      rw [evF_pair, evF_legSemi hX B l rows hr]
      simp [stX, sel2, rowStep, hn, hb]
    · have hb' : boundIn B l.args = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      rw [evF_pair, evF_legPos hX B l rows hr]
      simp [stX, sel2, rowStep, hn, hb']

theorem evF_legsF {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) :
    ∀ (legs : List Leg) (B : List Nat) (rows : List (List String)),
    (∀ r ∈ rows, r.length = B.length) →
    evF (legsF B legs rd) (stX rows X) = some (stX (legs.foldl (rowStep P) (B, rows)).2 X) ∧
      (legs.foldl (rowStep P) (B, rows)).1 = legsB B legs ∧
      ∀ r ∈ (legs.foldl (rowStep P) (B, rows)).2, r.length = (legsB B legs).length
  | [], B, rows, hr => ⟨by simp [legsF, evF_prim, prim_id], rfl, hr⟩
  | l :: ls, B, rows, hr => by
    have hst : rowStep P (B, rows) l = (nextB B l, (rowStep P (B, rows) l).2) := by
      rw [← rowStep_fst P B rows l]
    obtain ⟨h1, h2, h3⟩ := evF_legsF hX ls (nextB B l) (rowStep P (B, rows) l).2 (rowStep_len P B rows l hr)
    simp only [List.foldl_cons, legsF, legsB, evF_comp, evF_legForm hX B l rows hr, Option.bind_some]
    rw [hst]
    exact ⟨h1, h2, h3⟩

/-- A consequent's argument as a form on a row: a value, or the column of its variable. -/
def outF (B : List Nat) : Arg → Option Form
  | .var i => (B.idxOf? i).map fun k => .sel (k + 1)
  | .val c => some (.const (.a c))

/-- An argument's form reads the argument's value off a row. -/
theorem outF_val (B : List Nat) (r : List String) (hr : r.length = B.length) (a : Arg) (f : Form)
    (ha : outF B a = some f) : ∃ w, outVal B r a = some w ∧ evF f (row r) = some (.a w) := by
  cases a with
  | val c => simp [outF] at ha; subst ha; exact ⟨c, rfl, rfl⟩
  | var i =>
    simp only [outF] at ha
    cases hk : B.idxOf? i with
    | none => rw [hk] at ha; cases ha
    | some k =>
      rw [hk] at ha; simp at ha; subst ha
      have hkB : k < B.length := (List.getElem?_eq_some_iff.mp (idxOf?_get hk)).1
      refine ⟨r[k], by simp [outVal, hk, List.getElem?_eq_getElem (show k < r.length by omega)], ?_⟩
      rw [sel_row, List.getElem?_eq_getElem (show k < r.length by omega)]; rfl

/-- An argument without a form, a variable no leg binds, has no value on a row. -/
theorem outF_none (B : List Nat) (r : List String) (a : Arg) (ha : outF B a = none) : outVal B r a = none := by
  cases a with
  | val c => simp [outF] at ha
  | var i =>
    simp only [outF] at ha
    cases hk : B.idxOf? i with
    | none => simp [outVal, hk]
    | some k => rw [hk] at ha; cases ha

theorem out_some (B : List Nat) (r : List String) (hr : r.length = B.length) : ∀ (out : List Arg) (fs : List Form),
    out.mapM (outF B) = some fs →
      ∃ vs, out.mapM (outVal B r) = some vs ∧ fs.mapM (fun f => evF f (row r)) = some (vs.map Obj.a)
  | [], fs, h => by simp at h; subst h; exact ⟨[], rfl, rfl⟩
  | a :: out, fs, h => by
    simp only [List.mapM_cons] at h
    cases ha : outF B a with
    | none => rw [ha] at h; simp at h
    | some f =>
      cases hm : out.mapM (outF B) with
      | none => rw [ha, hm] at h; simp at h
      | some fs' =>
        rw [ha, hm] at h
        simp at h
        subst h
        obtain ⟨vs, hv, hf⟩ := out_some B r hr out fs' hm
        obtain ⟨w, hw, hfw⟩ := outF_val B r hr a f ha
        exact ⟨w :: vs, by simp [List.mapM_cons, hw, hv], by simp [List.mapM_cons, hfw, hf]⟩

theorem out_none (B : List Nat) (r : List String) : ∀ (out : List Arg), out.mapM (outF B) = none →
    out.mapM (outVal B r) = none
  | [], h => by simp at h
  | a :: out, h => by
    simp only [List.mapM_cons] at h ⊢
    cases ha : outF B a with
    | none => simp [outF_none B r a ha]
    | some f =>
      rw [ha] at h
      cases hm : out.mapM (outF B) with
      | some _ => rw [hm] at h; simp at h
      | none => simp [out_none B r out hm]

/-! ### Comparisons -/

/-- A comparison of what two forms answer, the second of them an argument's: of a data type that is said, its own form
alone. -/
def askF (op : Op) (b : Arg) (fa fb : Form) : Form := match op, b with
  | .typed, .val t => .comp (DataTypes.typeF t) fa
  | .untyped, .val t => .comp (.comp (.prim "not") (DataTypes.typeF t)) fa
  | _, _ => .comp (Compare.holdsF op) (.pair fa fb)

theorem evF_askF {op : Op} {b : Arg} {fa fb : Form} {x y : String} {X : Obj} (ha : evF fa X = some (.a x))
    (hb : evF fb X = some (.a y)) (hv : ∀ t, b = .val t → t = y) : evF (askF op b fa fb) X = some (tv (Join.holds op x y)) := by
  unfold askF
  split
  · rw [evF_comp, ha, Option.bind_some, DataTypes.evF_typeF, hv _ rfl]; rfl
  · rename_i t
    rw [evF_comp, ha, Option.bind_some, evF_comp, DataTypes.evF_typeF, hv _ rfl, Option.bind_some]
    show evF (.prim "not") (tv (DataTypes.ofType y x)) = some (tv (!DataTypes.ofType y x))
    cases DataTypes.ofType y x <;> rfl
  · simp only [evF_comp, evF_pair, ha, hb, Option.bind_some]
    exact Compare.evF_holdsF op x y

/-- A comparison as a test on a row: the operator's relation between its two arguments, each a value or a column;
false where an argument is a variable no leg binds. -/
def cmpF (B : List Nat) (c : Comp) : Form :=
  match outF B c.a, outF B c.b with
  | some fa, some fb => askF c.op c.b fa fb
  | _, _ => .const F

/-- Whether a row passes every comparison. -/
def cmpsF (B : List Nat) : List Comp → Form
  | [] => .const T
  | c :: cs => Compare.andF (cmpF B c) (cmpsF B cs)

/-- The rows that pass a rule's comparisons: every row, where it has none. -/
def passF (B : List Nat) (cs : List Comp) : Form := if cs.isEmpty then .prim "id" else .filter (cmpsF B cs)

theorem evF_cmpF (B : List Nat) (r : List String) (hr : r.length = B.length) (c : Comp) :
    evF (cmpF B c) (row r) = some (tv (match outVal B r c.a, outVal B r c.b with
      | some x, some y => Join.holds c.op x y
      | _, _ => false)) := by
  unfold cmpF
  cases ha : outF B c.a with
  | none => simp [outF_none B r c.a ha, evF_const, tv]
  | some fa =>
    obtain ⟨x, hx, hfx⟩ := outF_val B r hr c.a fa ha
    cases hb : outF B c.b with
    | none => simp [hx, outF_none B r c.b hb, evF_const, tv]
    | some fb =>
      obtain ⟨y, hy, hfy⟩ := outF_val B r hr c.b fb hb
      simp only [hx, hy]
      refine evF_askF hfx hfy fun t ht => ?_
      rw [ht] at hy
      exact Option.some.inj hy

theorem evF_cmpsF (B : List Nat) (r : List String) (hr : r.length = B.length) :
    ∀ cs : List Comp, evF (cmpsF B cs) (row r) = some (tv (cmpsRow B r cs))
  | [] => by simp [cmpsF, cmpsRow, evF_const, tv]
  | c :: cs => by
    rw [cmpsF, Compare.evF_andF (evF_cmpF B r hr c) (evF_cmpsF B r hr cs)]
    simp [cmpsRow, List.all_cons]

/-- The filter keeps exactly the rows that pass the comparisons. -/
theorem evF_passF (B : List Nat) (cs : List Comp) (rows : List (List String))
    (hr : ∀ r ∈ rows, r.length = B.length) :
    evF (passF B cs) (.q (rows.map row)) = some (.q ((rows.filter fun r => cmpsRow B r cs).map row)) := by
  unfold passF
  cases hc : cs.isEmpty
  · simp only [Bool.false_eq_true, ite_false]
    rw [evF_filter _ _ (fun y hy => by
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hy
      rw [evF_cmpsF B r (hr r hr') cs]; rfl)]
    rw [List.filter_map]
    congr 3
    apply List.filter_congr
    intro r hr'
    simp only [Function.comp_apply, evF_cmpsF B r (hr r hr') cs, holds_tv]
  · have : cs = [] := List.isEmpty_iff.mp hc
    subst this
    simp [evF_prim, prim_id, cmpsRow, List.filter_eq_self.mpr (fun _ _ => rfl)]

/-- A rule as one form: the rows after its legs, those that pass its comparisons, each made a fact of its
consequent. Its legs read their facts through rd. -/
def compileJR (jr : JRule) (rd : String → Form := rowsF) : Form :=
  match jr.out.mapM (outF (legsB [] jr.legs)) with
  | some fs =>
    .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs))))
      (.comp (passF (legsB [] jr.legs) jr.cmps)
        (.comp (.sel 1) (.comp (legsF [] jr.legs rd) (.pair (.const (.q [.q []])) (.prim "id")))))
  | none => .const (.q [])

/-- The rule's form answers what the rule derives over the population its reader reads: the emitted join is the join,
comparisons and all. -/
theorem compileJR_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (jr : JRule) :
    evF (compileJR jr rd) X = some (.q ((derive P jr).map Fact.obj)) := by
  rw [← rowsDerive_eq]
  have hstart : evF (.pair (.const (.q [.q []])) (.prim "id")) X = some (stX [[]] X) := by
    simp [evF_pair, evF_const, evF_prim, prim_id, stX, row]
  obtain ⟨hev, hB, hlen⟩ := evF_legsF hX jr.legs [] [[]] (by simp)
  unfold compileJR rowsDerive
  simp only [hB]
  rw [← List.filterMap_filter]
  have hlenF : ∀ r ∈ (jr.legs.foldl (rowStep P) ([], [[]])).2.filter (fun r => cmpsRow (legsB [] jr.legs) r jr.cmps),
      r.length = (legsB [] jr.legs).length := fun r hr => hlen r (List.mem_filter.mp hr).1
  cases hm : jr.out.mapM (outF (legsB [] jr.legs)) with
  | none =>
    simp only [evF_const]
    congr 2
    rw [eq_comm, List.map_eq_nil_iff, List.filterMap_eq_nil_iff]
    intro r _
    simp [out_none _ r _ hm]
  | some fs =>
    have key : ∀ (rows : List (List String)), (∀ r ∈ rows, r.length = (legsB [] jr.legs).length) →
        (rows.map row).mapM (evF (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs)))) =
          some ((rows.filterMap fun r =>
            (jr.out.mapM (outVal (legsB [] jr.legs) r)).map (jr.head, ·)).map Fact.obj) := by
      intro rows
      induction rows with
      | nil => intro _; rfl
      | cons r rows ih =>
        intro hr
        obtain ⟨vs, hv, hf⟩ := out_some _ r (hr r (by simp)) jr.out fs hm
        have he : evF (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs))) (row r) =
            some (Fact.obj (jr.head, vs)) := by
          simp [evF_comp, evF_pair, evF_const, evF_listF, hf, evF_prim, prim_apndl, Fact.obj]
        simp [List.mapM_cons, he, ih (fun r' hr' => hr r' (by simp [hr'])), hv]
    rw [evF_comp, evF_comp, evF_comp, evF_comp, hstart, Option.bind_some, hev, Option.bind_some, stX, sel1,
      Option.bind_some, evF_passF _ _ _ hlen, Option.bind_some, evF_alpha, key _ hlenF]
    rfl

/-- The rule's form answers what the rule derives: the emitted join is the join, comparisons and all. -/
theorem compileJR_correct (P : List Fact) (jr : JRule) :
    evF (compileJR jr) (popObj P) = some (.q ((derive P jr).map Fact.obj)) :=
  compileJR_correctR (rows_reads P) jr

end Core.JoinForm
