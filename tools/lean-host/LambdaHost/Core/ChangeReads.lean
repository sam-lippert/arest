import LambdaHost.Core.ChangeLevel
import LambdaHost.Core.MadeChange
import LambdaHost.Core.ReachReads
import LambdaHost.Core.RunsCost
import LambdaHost.Core.KeyedCost
import LambdaHost.Core.Calc

/-! # What a write's join reads, and that it is right

A write follows a change by joins that start at the changed facts and read each leg after them from the store (Change:
joinF). Here it is proved that such a join, run by the mu, answers the facts the rule concludes from the changed ones
over the whole population (joinF_run, mem_joinAt), although each leg is read only where a value is known: at a leg's
role the store is asked for the facts that have one of the rows' values there (readAt), and is asked for a whole fact
type only where no value of the leg is known, which the compile can list beforehand (joinAsks). -/
namespace Core.Change
open Mu Algebra JoinForm
open Reach (Calc Steady Rounds someAt valueAt? op bin each nilF)

/-- What the readers of a state answer, where the state stands for the population P: of the fact types and roles asked,
the facts that the reader is asked for, and none but facts of P. -/
structure Reader (J : Calc) (asks : List (String × Option Nat)) (X : Obj) (P : List Fact)
    (read : String → Option Nat → List String → List Fact) : Prop where
  run : ∀ k j xs, (k, j.map (· + 1)) ∈ asks →
    J.R (atF k j) (.q [.q (xs.map .a), X]) (popObj (read k j xs))
  sub : ∀ k j xs, ∀ f ∈ read k j xs, f ∈ P ∧ f.1 = k
  at' : ∀ k j xs f, f ∈ P → f.1 = k → valueAt? f (some j) ∈ xs → f ∈ read k (some j) xs
  all : ∀ k xs f, f ∈ P → f.1 = k → f ∈ read k none xs

/-- The literal relations a setting holds are those of the population. -/
def Lits (E : Setting) (P : List Fact) : Prop :=
  ∀ (k : String) (fs : List Fact), E.lits[k]? = some fs → ∀ f : Fact, f.1 = k → (f ∈ fs ↔ f ∈ P)

/-! ## The values known at a role -/

/-- The values known at a role of a leg, over rows of the variables B. -/
def valuesOf (B : List Nat) (l : Join.Leg) (rows : List (List String)) (j : Option Nat) : List String :=
  match j.bind (l.args[·]?) with
  | some (.var v) => ddS (rows.map fun r => r[B.idxOf v]?.getD "")
  | some (.val c) => [c]
  | none => []

private theorem idx_of {B : List Nat} {v : Nat} (h : v ∈ B) : B.idxOf? v = some (B.idxOf v) := by
  have : (B.idxOf? v).isSome := List.isSome_idxOf?.mpr h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp this
  rw [hk, Made.idxOf_of B hk]

/-- The role a leg is read at has a variable known before it, or states a value. -/
theorem role_known {E : Setting} {B : List Nat} {l : Join.Leg} {j : Nat} (h : roleOf E B l = some j) :
    ∃ a, l.args[j]? = some a ∧ ∀ v, a = .var v → v ∈ B := by
  have hm : j ∈ (l.args.zipIdx.filterMap fun (a, i) => match a with | .var v => if B.contains v then some i else none | _ => none) ++
      l.args.zipIdx.filterMap fun (a, i) => match a with | Join.Arg.val _ => some i | _ => none := by
    unfold roleOf at h
    simp only at h
    generalize (l.args.zipIdx.filterMap fun (a, i) => match a with | .var v => if B.contains v then some i else none | _ => none) ++
      l.args.zipIdx.filterMap (fun (a, i) => match a with | Join.Arg.val _ => some i | _ => none) = xs at h ⊢
    cases hf : xs.find? fun j => E.single.contains (l.ft, j) with
    | some y =>
      rw [hf] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      exact h ▸ List.mem_of_find?_eq_some hf
    | none =>
      rw [hf] at h
      simp only [Option.orElse_none] at h
      exact List.mem_of_head? h
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨⟨a, i⟩, hz, hs⟩ := List.mem_filterMap.mp hm
    have hz := (List.mem_zipIdx_iff_getElem?.mp hz)
    cases a with
    | val c => cases hs
    | var v =>
      simp only at hs
      split at hs
      · rename_i hv
        cases hs
        exact ⟨_, hz, fun w hw => by cases hw; simpa using hv⟩
      · cases hs
  · obtain ⟨⟨a, i⟩, hz, hs⟩ := List.mem_filterMap.mp hm
    have hz := (List.mem_zipIdx_iff_getElem?.mp hz)
    cases a with
    | val c => cases hs; exact ⟨_, hz, fun w hw => by cases hw⟩
    | var v => cases hs

/-- What the checks of a leg hold a fact to at a place: the value the leg states there, or the row's value of the
variable there. -/
theorem checks_at (r v : List String) : ∀ (as : List Join.Arg) (j : Nat) (B : List Nat) (S : List Src), S.length = B.length →
    chksOk r v j (planArgs B S j as).1 = true → ∀ (i : Nat) (a : Join.Arg), as[i]? = some a →
      (∀ c, a = .val c → v[j + i]? = some c) ∧ ∀ x k, a = .var x → B.idxOf? x = some k → v[j + i]? = S[k]?.bind (srcVal r v)
  | [], _, _, _, _, _, i, a, h => by simp at h
  | .val c :: as, j, B, S, hl, hc, i, a, h => by
    simp only [planArgs, chksOk, Bool.and_eq_true] at hc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨fun d hJ => ?_, fun x k hx => nomatch hx⟩
      cases hJ
      simpa [chkB] using hc.1
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact checks_at r v as (j + 1) B S hl hc.2 i a h
  | .var y :: as, j, B, S, hl, hc, i, a, h => by
    cases hk : B.idxOf? y with
    | some m =>
      simp only [planArgs, hk, chksOk, Bool.and_eq_true] at hc
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        refine ⟨fun d hJ => (nomatch hJ), fun x k hx hk' => ?_⟩
        cases hx
        rw [hk] at hk'
        cases hk'
        have hm : m < S.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp (idxOf?_get hk)).1
        have := hc.1
        simp only [chkB, List.getElem?_eq_getElem hm, Option.getD_some, beq_iff_eq] at this
        rw [List.getElem?_eq_getElem hm, Option.bind_some, Nat.add_zero, this]
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact checks_at r v as (j + 1) B S hl hc.2 i a h
    | none =>
      simp only [planArgs, hk, chksOk, Bool.and_eq_true] at hc
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        refine ⟨fun d hJ => (nomatch hJ), fun x k hx hk' => ?_⟩
        cases hx
        rw [hk] at hk'
        cases hk'
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        rw [show j + (i + 1) = j + 1 + i by omega]
        obtain ⟨h1, h2⟩ := checks_at r v as (j + 1) (B ++ [y]) (S ++ [.fld j]) (by simp [hl]) hc.2 i a h
        refine ⟨h1, fun x k hx hk' => ?_⟩
        have hb : k < B.length := (List.getElem?_eq_some_iff.mp (idxOf?_get hk')).1
        rw [h2 x k hx (by rw [List.idxOf?, List.findIdx?_append, ← List.idxOf?, hk']; rfl), List.getElem?_append_left (by omega)]

/-- A fact a row matches at a leg has, at the role the leg is read at, one of the values known there. -/
theorem value_known {E : Setting} {B : List Nat} {l : Join.Leg} {rows : List (List String)} {r v r' : List String} {j : Nat}
    (hj : roleOf E B l = some j) (hr : r ∈ rows)
    (h : rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v = some r') :
    valueAt? (l.ft, v) (some j) ∈ valuesOf B l rows (some j) := by
  obtain ⟨a, ha, hv⟩ := role_known hj
  have hc : chksOk r v 0 (planLeg B l).1 = true := by
    unfold rowMatch at h
    split at h
    · rename_i hh; exact (Bool.and_eq_true _ _ ▸ hh).2
    · cases h
  obtain ⟨h1, h2⟩ := checks_at r v l.args 0 B (rowSrcs B.length) (by simp [rowSrcs]) hc j a ha
  rw [Nat.zero_add] at h1 h2
  show (v[j]?).getD "" ∈ _
  unfold valuesOf
  rw [Option.bind_some, ha]
  cases a with
  | val c => simp [h1 c rfl]
  | var x =>
    have hx := hv x rfl
    have hk := idx_of hx
    have hb : B.idxOf x < B.length := (List.getElem?_eq_some_iff.mp (idxOf?_get hk)).1
    rw [h2 x _ rfl hk, mem_ddS]
    refine List.mem_map.mpr ⟨r, hr, ?_⟩
    simp [rowSrcs, List.getElem?_range hb, srcVal]

/-! ## A leg over the facts read for it -/

/-- The facts a leg is joined with: those of a literal relation, or what is read at the leg's role for the values known
there. -/
def readAt (E : Setting) (read : String → Option Nat → List String → List Fact) (B : List Nat) (l : Join.Leg)
    (rows : List (List String)) : List Fact :=
  match E.lits[l.ft]? with
  | some fs => fs
  | none => read l.ft (roleOf E B l) (valuesOf B l rows (roleOf E B l))

/-- Two populations that agree on the facts a row matches leave the same rows of a leg, as sets of rows do. -/
theorem rowStep_agree {P P' : List Fact} {B : List Nat} {l : Join.Leg} {rows rows' : List (List String)}
    (hrows : ∀ r, r ∈ rows ↔ r ∈ rows')
    (hP : ∀ r ∈ rows, ∀ v, (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome →
      ((l.ft, v) ∈ P ↔ (l.ft, v) ∈ P')) (r : List String) :
    r ∈ (rowStep P (B, rows) l).2 ↔ r ∈ (rowStep P' (B, rows') l).2 := by
  have ty : ∀ (Q : List Fact) (v : List String), v ∈ ofType Q l.ft ↔ (l.ft, v) ∈ Q := fun Q v => mem_ofType
  unfold rowStep
  by_cases hn : l.neg = true
  · simp only [hn, ↓reduceIte, List.mem_filter, hrows, List.all_eq_true]
    refine and_congr_right fun hr => forall_congr' fun v => ?_
    rw [ty, ty]
    have hr := (hrows r).mpr hr
    cases hm : rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v with
    | none => simp
    | some w => rw [hP r hr v (by rw [hm]; rfl)]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [List.mem_filter, hrows, List.any_eq_true]
      refine and_congr_right fun hr => exists_congr fun v => ?_
      rw [ty, ty]
      have hr := (hrows r).mpr hr
      exact ⟨fun ⟨a, b⟩ => ⟨(hP r hr v b).mp a, b⟩, fun ⟨a, b⟩ => ⟨(hP r hr v b).mpr a, b⟩⟩
    · simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨r0, hr, v, hv, hm⟩
        exact ⟨r0, (hrows r0).mp hr, v, (ty _ _).mpr ((hP r0 hr v (by rw [hm]; rfl)).mp ((ty _ _).mp hv)), hm⟩
      · rintro ⟨r0, hr, v, hv, hm⟩
        have hr := (hrows r0).mpr hr
        exact ⟨r0, hr, v, (ty _ _).mpr ((hP r0 hr v (by rw [hm]; rfl)).mpr ((ty _ _).mp hv)), hm⟩

section
variable {J : Calc} {E : Setting} {asks : List (String × Option Nat)} {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact}

/-- What is read for a leg holds every fact of the population that one of its rows matches. -/
theorem readAt_agrees (h : Reader J asks X P read) (hL : Lits E P) {B : List Nat} {l : Join.Leg}
    {rows : List (List String)} :
    ∀ r ∈ rows, ∀ v, (rowMatch l.args.length (planLeg B l).1 (planLeg B l).2.2 r v).isSome →
      ((l.ft, v) ∈ readAt E read B l rows ↔ (l.ft, v) ∈ P) := by
  intro r hr v hm
  unfold readAt
  split
  · rename_i fs hf; exact hL _ _ hf _ rfl
  · refine ⟨fun hf => (h.sub _ _ _ _ hf).1, fun hf => ?_⟩
    cases hj : roleOf E B l with
    | none => exact h.all _ _ _ hf rfl
    | some j =>
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hm
      exact h.at' _ _ _ _ hf rfl (value_known hj hr hr')

/-- The rows after the legs, each leg over what is read for it, while a row is left. -/
def rowsAt (E : Setting) (read : String → Option Nat → List String → List Fact) :
    List Nat → List Join.Leg → List (List String) → List (List String)
  | _, [], rows => rows
  | B, l :: ls, rows => if rows.isEmpty then rows else
      rowsAt E read (nextB B l) ls (rowStep (readAt E read B l rows) (B, rows) l).2

private theorem fold_empty (P : List Fact) : ∀ (ls : List Join.Leg) (B : List Nat), (ls.foldl (rowStep P) (B, [])).2 = []
  | [], _ => rfl
  | l :: ls, B => by
    have : rowStep P (B, []) l = ((rowStep P (B, []) l).1, []) := by unfold rowStep; split <;> simp
    rw [List.foldl_cons, this, fold_empty P ls]

/-- The rows are those of the legs over the whole population. -/
theorem mem_rowsAt (h : Reader J asks X P read) (hL : Lits E P) : ∀ (ls : List Join.Leg) (B : List Nat)
    (rows rows' : List (List String)), (∀ r ∈ rows, r.length = B.length) → (∀ r, r ∈ rows ↔ r ∈ rows') →
    ∀ r, r ∈ rowsAt E read B ls rows ↔ r ∈ (ls.foldl (rowStep P) (B, rows')).2
  | [], _, _, _, _, hs, r => hs r
  | l :: ls, B, rows, rows', hlen, hs, r => by
    unfold rowsAt
    by_cases he : rows.isEmpty = true
    · have h0 : rows = [] := List.isEmpty_iff.mp he
      subst h0
      have h1 : rows' = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by simpa using (hs r).mpr hr
      subst h1
      rw [ite_eq_left he, fold_empty P (l :: ls) B]
    · rw [ite_eq_right he, List.foldl_cons]
      have hst : rowStep P (B, rows') l = (nextB B l, (rowStep P (B, rows') l).2) := by rw [← rowStep_fst P B rows' l]
      rw [hst]
      exact mem_rowsAt h hL ls (nextB B l) _ _ (rowStep_len _ B rows l hlen)
        (rowStep_agree hs (readAt_agrees h hL)) r

theorem rowsAt_len : ∀ (ls : List Join.Leg) (B : List Nat) (rows : List (List String)),
    (∀ r ∈ rows, r.length = B.length) → ∀ r ∈ rowsAt E read B ls rows, r.length = (legsB B ls).length ∨ rows = []
  | [], _, _, hlen, r, hr => .inl (hlen r hr)
  | l :: ls, B, rows, hlen, r, hr => by
    unfold rowsAt at hr
    split at hr
    · rename_i he; exact .inr (List.isEmpty_iff.mp he)
    · rcases rowsAt_len ls (nextB B l) _ (rowStep_len _ B rows l hlen) r hr with h | h
      · exact .inl h
      · rw [h] at hr
        have : rowsAt E read (nextB B l) ls [] = [] := by cases ls <;> simp [rowsAt]
        rw [this] at hr
        cases hr

/-! ## The forms run -/

/-- Each leg's rows are fewer than a selector counts. -/
def Few (E : Setting) (read : String → Option Nat → List String → List Fact) :
    List Nat → List Join.Leg → List (List String) → Prop
  | _, [], rows => rows.length < 2 ^ 62
  | B, l :: ls, rows => rows.length < 2 ^ 62 ∧ (rows ≠ [] →
      Few E read (nextB B l) ls (rowStep (readAt E read B l rows) (B, rows) l).2)

theorem Few.head {B : List Nat} {ls : List Join.Leg} {rows : List (List String)} (h : Few E read B ls rows) :
    rows.length < 2 ^ 62 := by cases ls; exact h; exact h.1

variable (hJ : Steady J)
include hJ

/-- The values known at a role, off the rows. -/
theorem valuesF_run {B : List Nat} {l : Join.Leg} {rows : List (List String)} {j : Option Nat}
    (hj : ∀ i, j = some i → ∀ v, l.args[i]? = some (.var v) → v ∈ B) (hlen : ∀ r ∈ rows, r.length = B.length)
    (few : rows.length < 2 ^ 62) :
    J.R (valuesF B l j) (.q (rows.map row)) (.q ((valuesOf B l rows j).map .a)) := by
  unfold valuesF valuesOf
  cases ha : j.bind (l.args[·]?) with
  | none => exact .const hJ
  | some a =>
    cases a with
    | val c => exact .const hJ
    | var v =>
      obtain ⟨i, hi, hv⟩ := Option.bind_eq_some_iff.mp ha
      have hb : B.idxOf v < B.length := List.idxOf_lt_length_iff.mpr (hj i hi v hv)
      have cells : J.R (each (.sel (B.idxOf v + 1)) (.prim "id")) (.q (rows.map row))
          (.q ((rows.map fun r => r[B.idxOf v]?.getD "").map .a)) := by
        refine .comp hJ (.pure hJ rfl (by rw [evF_prim, prim_id])) ?_
        rw [List.map_map]
        refine .each hJ fun r hr => .pure hJ rfl ?_
        have hr := hlen r hr
        rw [row, evF_sel]
        simp [List.getElem?_eq_getElem (show B.idxOf v < r.length by omega)]
      have := Calc.R.dedup hJ cells (by simpa using few)
      rw [dedupL_atoms] at this
      exact this

/-- One leg, its facts read from the state. -/
theorem legAt_run (h : Reader J asks X P read) {B : List Nat} {l : Join.Leg} {rows : List (List String)}
    (hasks : E.lits[l.ft]? = none → (l.ft, (roleOf E B l).map (· + 1)) ∈ asks)
    (hlen : ∀ r ∈ rows, r.length = B.length) (few : rows.length < 2 ^ 62) :
    J.R (legAtF E B l) (stX rows X) (stX (rowStep (readAt E read B l rows) (B, rows) l).2 X) := by
  have one : J.R (.sel 1) (stX rows X) (.q (rows.map row)) := .pure hJ rfl (by simp [stX, sel1])
  have two : J.R (.sel 2) (stX rows X) X := .pure hJ rfl (by simp [stX, sel2])
  unfold legAtF
  refine .pair hJ (.comp hJ (u := stX (rowStep (readAt E read B l rows) (B, rows) l).2 (popObj (readAt E read B l rows)))
    (.comp hJ (u := stX rows (popObj (readAt E read B l rows))) (.pair hJ one ?_) ?_) (.pure hJ rfl (by simp [stX, sel1]))) two
  · unfold readAt
    cases hl : E.lits[l.ft]? with
    | some fs => exact .const hJ
    | none =>
      refine .comp hJ (.pair hJ (.comp hJ one (valuesF_run hJ ?_ hlen few)) two) (h.run _ _ _ (hasks hl))
      intro i hi v hv
      obtain ⟨a, ha, hv'⟩ := role_known hi
      exact hv' v (by rw [hv] at ha; exact (Option.some.inj ha).symm)
  · exact .pure hJ (legForm_noDedup B l) (evF_legForm (rows_reads _) B l rows hlen)

/-- The legs, each over what is read for it, while a row is left. -/
theorem legsAt_run (h : Reader J asks X P read) : ∀ (ls : List Join.Leg) (B : List Nat) (rows : List (List String)),
    (∀ a ∈ legsAsk E B ls, a ∈ asks) → (∀ r ∈ rows, r.length = B.length) → Few E read B ls rows →
    J.R (legsAtF E B ls) (stX rows X) (stX (rowsAt E read B ls rows) X)
  | [], _, _, _, _, _ => .pure hJ rfl (by show evF (.prim "id") _ = _; rw [evF_prim, prim_id]; rfl)
  | l :: ls, B, rows, hasks, hlen, few => by
    unfold legsAtF rowsAt
    refine .when hJ (b := rows.isEmpty) rfl ?_ (fun he => ?_) (fun he => ?_)
    · simp only [op, evF_comp, stX, sel1, Option.bind_some, evF_prim, prim_null]
      cases rows <;> rfl
    · rw [ite_eq_left he]
      exact .pure hJ rfl (by rw [evF_prim, prim_id])
    · rw [ite_eq_right (by simp [he])]
      have ne : rows ≠ [] := fun h0 => by rw [h0] at he; cases he
      refine .comp hJ (legAt_run hJ h (fun hl => hasks _ ?_) hlen few.head) (legsAt_run h ls (nextB B l) _
        (fun a ha => hasks a ?_) (rowStep_len _ B rows l hlen) (few.2 ne))
      · unfold legsAsk
        have : E.lits.contains l.ft = false := by rw [Std.HashMap.contains_eq_isSome_getElem?, hl]; rfl
        simp [this]
      · unfold legsAsk
        exact List.mem_append_right _ ha

/-! ## A rule from the facts a change made -/

/-- What a rule concludes with its first leg one of the facts D and its other legs over what is read for them. -/
def joinAt (E : Setting) (read : String → Option Nat → List String → List Fact) (D : List Fact) (q : Join.JRule) : List Fact :=
  match q.legs with
  | [] => []
  | l :: ls => rowsOut q (legsB (nextB [] l) ls) (rowsAt E read (nextB [] l) ls (rowStep D ([], [[]]) l).2)

/-- The rows of each leg of a rule from the facts D are fewer than a selector counts. -/
def FewOf (E : Setting) (read : String → Option Nat → List String → List Fact) (D : List Fact) (q : Join.JRule) : Prop :=
  match q.legs with
  | [] => True
  | l :: ls => Few E read (nextB [] l) ls (rowStep D ([], [[]]) l).2

/-- A rule's join from the facts it is given, run by the mu: what the rule concludes of them over what is read. -/
theorem joinF_run (h : Reader J asks X P read) {q : Join.JRule} (hasks : ∀ a ∈ joinAsks E q, a ∈ asks) {D : List Fact}
    (few : FewOf E read D q) : J.R (joinF E q) (.q [popObj D, X]) (popObj (joinAt E read D q)) := by
  unfold joinF joinAt
  unfold joinAsks at hasks
  unfold FewOf at few
  cases hl : q.legs with
  | nil => exact .const hJ
  | cons l ls =>
    rw [hl] at hasks few
    simp only at hasks few ⊢
    have len1 : ∀ r ∈ (rowStep D ([], [[]]) l).2, r.length = (nextB [] l).length := rowStep_len D [] [[]] l (by simp)
    cases hm : q.out.mapM (outF (legsB (nextB [] l) ls)) with
    | none =>
      simp only
      have : rowsOut q (legsB (nextB [] l) ls) (rowsAt E read (nextB [] l) ls (rowStep D ([], [[]]) l).2) = [] := by
        rw [rowsOut, List.filterMap_eq_nil_iff]
        intro r _
        simp [out_none _ r _ hm]
      rw [this]
      exact .const hJ
    | some fs =>
      simp only
      have first : J.R (.comp (.sel 1) (.comp (legForm [] l) (.pair (.const (.q [.q []])) (.sel 1))))
          (.q [popObj D, X]) (.q ((rowStep D ([], [[]]) l).2.map row)) := by
        refine .comp hJ (u := stX (rowStep D ([], [[]]) l).2 (popObj D)) (.comp hJ (u := stX [[]] (popObj D))
          (.pair hJ (.const hJ) (.pure hJ rfl (by simp [sel1]))) ?_) (.pure hJ rfl (by simp [stX, sel1]))
        exact .pure hJ (legForm_noDedup [] l) (evF_legForm (rows_reads D) [] l [[]] (by simp))
      refine .comp hJ (u := .q ((rowsAt E read (nextB [] l) ls (rowStep D ([], [[]]) l).2).map row))
        (.comp hJ (.comp hJ (u := stX (rowStep D ([], [[]]) l).2 X)
        (.pair hJ first (.pure hJ rfl (by simp [sel2]))) (legsAt_run hJ h ls _ _ hasks len1 few))
        (.pure hJ rfl (by simp [stX, sel1]))) ?_
      refine .pure hJ (outRowsF_noDedup _ _ _ (outF_noDedup _ _ _ hm)) (evF_outRows q _ fs hm _ fun r hr => ?_)
      rcases rowsAt_len ls _ _ len1 r hr with h | h
      · exact h
      · rw [h] at hr
        have : rowsAt E read (nextB [] l) ls [] = [] := by cases ls <;> simp [rowsAt]
        rw [this] at hr
        cases hr

omit hJ in
/-- And that is what the rule concludes of them over the whole population. -/
theorem mem_joinAt (h : Reader J asks X P read) (hL : Lits E P) {q : Join.JRule} {D : List Fact} (f : Fact) :
    f ∈ joinAt E read D q ↔ f ∈ Join.deriveFrom P D q := by
  obtain ⟨head, out, legs, cmps⟩ := q
  cases legs with
  | nil => simp [joinAt, Join.deriveFrom]
  | cons l ls =>
    have hd0 : ∀ e ∈ ([[]] : List Join.Env), Dom e [] := by
      intro e he; simp at he; subst he; intro i; simp
    obtain ⟨hs1, hdom1⟩ := step_sim D l [] [[]] hd0
    rw [show ([[]] : List Join.Env).map (toRow []) = [[]] from rfl, rowStep_fst] at hs1 hdom1
    have hr1 : (rowStep D ([], [[]]) l).2 = (Join.step D [[]] l).map (toRow (nextB [] l)) := by rw [hs1]
    obtain ⟨hrows, hdom⟩ := sim_fold P ls (nextB [] l) (Join.step D [[]] l) hdom1
    have hlen1 : ∀ r ∈ (rowStep D ([], [[]]) l).2, r.length = (nextB [] l).length := rowStep_len D [] [[]] l (by simp)
    have hJ : (ls.foldl (rowStep P) (nextB [] l, (Join.step D [[]] l).map (toRow (nextB [] l)))).1 = legsB (nextB [] l) ls :=
      (evF_legsF (rows_reads P) ls (nextB [] l) _ (by rw [← hr1]; exact hlen1)).2.1
    rw [hJ] at hrows hdom
    have hout : Join.deriveFrom P D ⟨head, out, l :: ls, cmps⟩ = rowsOut ⟨head, out, l :: ls, cmps⟩ (legsB (nextB [] l) ls)
          ((ls.foldl (rowStep P) (nextB [] l, (Join.step D [[]] l).map (toRow (nextB [] l)))).2) := by
      rw [hrows, rowsOut_envs _ _ _ hdom]
      rfl
    rw [hout, ← hr1]
    simp only [joinAt, rowsOut, List.mem_filterMap]
    exact exists_congr fun r => and_congr_left fun _ => mem_rowsAt h hL ls _ _ _ hlen1 (fun _ => Iff.rfl) r

end

/-! ## A state's own facts, by their types -/

/-- Neighbours of one key in groups: of a key, the groups hold what the list holds of it, in its order. -/
theorem runs_of {β : Type} (key : β → String) (k : String) : ∀ S : List β,
    ((DS.runsL (fun a b => key a == key b) S).filter fun r => (r.head?.map key) == some k).flatten = S.filter (key · == k)
  | [] => rfl
  | [x] => by by_cases h : key x = k <;> simp [DS.runsL, h]
  | x :: y :: r => by
    have ih := runs_of key k (y :: r)
    rw [DS.runsL]
    by_cases hxy : (key x == key y) = true
    · rw [ite_eq_left hxy]
      have hxy : key x = key y := by simpa using hxy
      cases hr : DS.runsL (fun a b => key a == key b) (y :: r) with
      | nil =>
        have := runsL_first key y r
        rw [hr] at this
        cases this
      | cons g gs =>
        have hg : g.head?.map key = some (key y) := by
          have := runsL_first key y r
          rw [hr] at this
          simpa using this
        rw [hr] at ih
        show ((x :: g) :: gs |>.filter _).flatten = _
        rw [List.filter_cons, List.filter_cons (x := x)] 
        rw [List.filter_cons, hg] at ih
        simp only [List.head?_cons, Option.map_some, hxy] at ih ⊢
        by_cases hk : key y = k
        · simp [hk] at ih ⊢; exact ih
        · simp [hk] at ih ⊢; exact ih
    · rw [ite_eq_right hxy, List.filter_cons, List.filter_cons (x := x)]
      by_cases hk : key x = k
      · simp [hk]; exact ih
      · simp [hk]; exact ih
where
  runsL_first {β : Type} (key : β → String) (y : β) (r : List β) :
      ((DS.runsL (fun a b => key a == key b) (y :: r)).head?.bind List.head?).map key = some (key y) := by
    cases r with
    | nil => rfl
    | cons z r =>
      rw [DS.runsL]
      split
      · cases DS.runsL (fun a b => key a == key b) (z :: r) <;> rfl
      · rfl

section
variable {J : Calc} (hJ : Steady J)
include hJ

/-- rmap:runs over pairs of a name and something: the neighbours of one name together. -/
theorem runs_run {α : Type} (name : α → String) (enc : α → Obj) (xs : List α) (few : xs.length < 2 ^ 61) :
    J.R (.prim "rmap:runs") (.q (xs.map fun x => .q [.a (name x), enc x]))
      (.q ((DS.runsL (fun a b => name a == name b) xs).map fun r => .q (r.map fun x => .q [.a (name x), enc x]))) := by
  exact hJ.runs name enc xs few

/-- Facts by their types: each run of neighbours of one fact type under its name, found by key. -/
def typeOf (r : List Fact) : String := (r.head?.map (·.1)).getD ""
def typeRuns (L : List Fact) : List (List Fact) := DS.runsL (fun a b => a.1 == b.1) L
def indexO (L : List Fact) : Obj :=
  if L.isEmpty then .q [] else Sql.keyed ((typeRuns L).map fun r => .q (.a (typeOf r) :: [popObj r]))

omit hJ in
theorem typeRuns_ne {L : List Fact} : ∀ r ∈ typeRuns L, ∃ f fs, r = f :: fs := by
  intro r hr
  have := runsL_ne _ L r hr
  cases r with
  | nil => exact absurd rfl this.1
  | cons f fs => exact ⟨f, fs, rfl⟩

theorem byTypeF_run {L : List Fact} (few : L.length < 2 ^ 61) : J.R byTypeF (popObj L) (indexO L) := by
  have self : ∀ {x : Obj}, J.R (.prim "id") x x := .pure hJ rfl (by rw [evF_prim, prim_id])
  show J.R (.cond (op "null" (.prim "id")) nilF (op "theta:keyed" (.pair (.const (.n 1))
    (each (.pair (.comp (.sel 1) (.sel 1)) (each (.sel 2) (.prim "id"))) (op "rmap:runs" (each (.pair (.sel 1) (.prim "id")) (.prim "id"))))))) _ _
  refine .when hJ (b := L.isEmpty) rfl ?_ (fun he => ?_) (fun he => ?_)
  · simp only [op, evF_comp, evF_prim, prim_id, Option.bind_some, popObj, prim_null]
    cases L <;> rfl
  · rw [indexO, ite_eq_left he]; exact .const hJ
  · rw [indexO, ite_eq_right (by simp [he])]
    have pairs : J.R (each (.pair (.sel 1) (.prim "id")) (.prim "id")) (popObj L)
        (.q (L.map fun f => .q [.a f.1, f.obj])) :=
      .comp hJ self (.each hJ fun f _ => .pair hJ (.pure hJ rfl rfl) self)
    have runs := Calc.R.comp hJ pairs (runs_run hJ (fun f : Fact => f.1) Fact.obj L few)
    have rows : J.R (each (.pair (.comp (.sel 1) (.sel 1)) (each (.sel 2) (.prim "id")))
        (op "rmap:runs" (each (.pair (.sel 1) (.prim "id")) (.prim "id")))) (popObj L)
        (.q ((typeRuns L).map fun r => .q (.a (typeOf r) :: [popObj r]))) := by
      refine .comp hJ runs (.each hJ fun r hr => ?_)
      obtain ⟨f, fs, rfl⟩ := typeRuns_ne r hr
      exact .pair hJ (.pure hJ rfl rfl) (.comp hJ self (.each hJ fun g _ => .pure hJ rfl rfl))
    refine .op hJ rfl (.pair hJ (.const hJ) rows) ?_
    obtain ⟨ix, hix, _⟩ := Keyed.keyed_find ((typeRuns L).map fun r => .q (.a (typeOf r) :: [popObj r]))
      (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩)
      (by have := runsL_length (fun (a b : Fact) => a.1 == b.1) L; simp [typeRuns]; omega)
    rw [Sql.keyed, hix, Option.getD_some, show prim "theta:keyed" _ = keyedP _ from rfl, hix]

omit hJ in
theorem indexO_finds {L : List Fact} (few : L.length < 2 ^ 61) (he : L ≠ []) (k : String) :
    prim "theta:at_key" (.q [.a k, indexO L]) = some (.q (((typeRuns L).filter fun r => typeOf r == k).map fun r =>
      .q (.a (typeOf r) :: [popObj r]))) := by
  rw [indexO, ite_eq_right (by simpa using he), Reach.keyed_find (typeRuns L) (fun r => .a (typeOf r)) (fun r => [popObj r])
    (by have := runsL_length (fun (a b : Fact) => a.1 == b.1) L; simp [typeRuns]; omega)]
  rfl

omit hJ in
theorem typeRuns_of (L : List Fact) (k : String) : ((typeRuns L).filter fun r => typeOf r == k).flatten = L.filter (·.1 == k) := by
  rw [← runs_of (fun f : Fact => f.1) k L]
  congr 1
  refine List.filter_congr fun r hr => ?_
  obtain ⟨f, fs, rfl⟩ := typeRuns_ne r hr
  simp [typeOf]

/-- A state: the database, the facts lost and gained, and each of the two by fact type. -/
def stateO (db : Obj) (lost gained : List Fact) : Obj := .q [db, popObj lost, popObj gained, indexO lost, indexO gained]

/-- What a state's own facts are of one fact type, found by its name. -/
theorem ofIt_run {L : List Fact} (few : L.length < 2 ^ 61) {k : String} {g : Form} {x : Obj}
    (hg : J.R g x (indexO L)) (hk : J.R (.sel 2) x (.a k)) :
    J.R (.cond (op "null" g) nilF (op "concat" (each (.sel 2) (bin "theta:at_key" (.sel 2) g)))) x
      (popObj (L.filter (·.1 == k))) := by
  by_cases he : L = []
  · subst he
    refine .cond hJ (b := true) (.op hJ rfl hg (by simp [indexO, prim_null, tv])) (fun _ => .const hJ) (fun h => by cases h)
  · have ne : indexO L ≠ .q [] := by
      intro h
      have := indexO_finds few he k
      rw [h, JoinForm.prim_atKey] at this
      simp [atKeyP, lookO] at this
    refine .cond hJ (b := false) (.op hJ rfl hg ?_) (fun h => by cases h) (fun _ => ?_)
    · cases hx : indexO L with
      | q xs => cases xs with
        | nil => exact absurd hx ne
        | cons => rfl
      | _ =>
        have := indexO_finds few he k
        rw [hx, JoinForm.prim_atKey] at this
        simp [atKeyP, lookO] at this
    · have found := Calc.R.bin (k := "theta:at_key") hJ rfl hk hg (indexO_finds few he k)
      have facts : J.R (each (.sel 2) (bin "theta:at_key" (.sel 2) g)) x
          (.q (((typeRuns L).filter fun r => typeOf r == k).map popObj)) := .comp hJ found (.each hJ fun r _ => .pure hJ rfl rfl)
      refine .op hJ rfl facts ?_
      rw [prim_concat_pops, typeRuns_of]
where
  prim_concat_pops (rs : List (List Fact)) : prim "concat" (.q (rs.map popObj)) = some (popObj rs.flatten) := by
    have := prim_concat (rs.map fun r => r.map Fact.obj)
    rw [List.map_map] at this
    rw [popObj, List.map_flatten]
    exact this

/-- The facts of a fact type that the store holds, less those the state lost, and those it gained. -/
def heldOf (lost gained : List Fact) (k : String) (S : List Fact) : List Fact :=
  (S.filter fun f => !decide (f ∈ lost.filter (·.1 == k))) ++ gained.filter (·.1 == k)

theorem heldF_run {db : Obj} {lost gained S : List Fact} (fewL : lost.length < 2 ^ 61) (fewG : gained.length < 2 ^ 61) (k : String) :
    J.R heldF (.q [stateO db lost gained, .a k, popObj S]) (popObj (heldOf lost gained k S)) := by
  have l := ofIt_run hJ fewL (k := k) (g := .comp (.sel 4) (.sel 1)) (x := .q [stateO db lost gained, .a k, popObj S])
    (.pure hJ rfl rfl) (.pure hJ rfl rfl)
  have g := ofIt_run hJ fewG (k := k) (g := .comp (.sel 5) (.sel 1)) (x := .q [stateO db lost gained, .a k, popObj S])
    (.pure hJ rfl rfl) (.pure hJ rfl rfl)
  refine .comp hJ (u := .q [popObj S, popObj (lost.filter (·.1 == k)), popObj (gained.filter (·.1 == k))])
    (.cons hJ (.pure hJ rfl rfl) (.cons hJ l (.cons hJ g (.nil hJ)))) ?_
  unfold heldOf
  generalize lost.filter (·.1 == k) = A
  generalize gained.filter (·.1 == k) = G
  have kept : J.R (.cond (op "null" (.sel 2)) (.sel 1) (.comp diffF (.pair (.sel 1) (.sel 2))))
      (.q [popObj S, popObj A, popObj G]) (popObj (S.filter fun f => !decide (f ∈ A))) := by
    refine .when hJ (b := A.isEmpty) rfl (by cases A <;> rfl) (fun he => ?_) fun _ => ?_
    · rw [List.isEmpty_iff.mp he, (List.filter_eq_self (p := fun f => !decide (f ∈ ([] : List Fact)))).mpr (by simp)]
      exact .pure hJ rfl rfl
    · exact .comp hJ (.pair hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl)) (.pure hJ diffF_noDedup (diffF_facts S A))
  refine .when hJ (b := G.isEmpty) rfl (by cases G <;> rfl) (fun he => ?_) fun _ => ?_
  · obtain rfl := List.isEmpty_iff.mp he
    rw [List.append_nil]; exact kept
  · refine .bin hJ rfl kept (.pure hJ rfl rfl) ?_
    simpa using ofIt_run.prim_concat_pops [S.filter fun f => !decide (f ∈ A), G]

/-! ## The definitions that changed facts call, by their names -/

/-- What names a fact's definitions, as a text (cellF). -/
def cellName (apart : List String) (p : String) (f : Fact) : String :=
  if f.1 ∈ apart then "".intercalate [p, f.1, " ", f.2[1]?.getD ""] else "".intercalate [p, f.1]

theorem implode_run (sep : String) (ys : List String) :
    J.R (.prim "implode") (.q [.a sep, .q (ys.map .a)]) (.a (sep.intercalate ys)) := hJ.implode sep ys

theorem cellF_run {apart : List String} (p : String) {f : Fact}
    (wide : f.1 ∈ apart → 1 < f.2.length) : J.R (cellF apart p) f.obj (.a (cellName apart p f)) := by
  have type : J.R (.sel 1) f.obj (.a f.1) := .pure hJ rfl rfl
  have plain : J.R (op "implode" (.pair (.const (.a "")) (Core.listF [.const (.a p), .sel 1]))) f.obj
      (.a ("".intercalate [p, f.1])) :=
    .comp hJ (.pair hJ (.const hJ) (.cons hJ (.const hJ) (.cons hJ type (.nil hJ)))) (implode_run hJ "" [p, f.1])
  unfold cellF
  simp only
  split
  · rename_i he
    have : f.1 ∉ apart := by simp [List.isEmpty_iff.mp he]
    rw [cellName, ite_eq_right this]; exact plain
  · refine .when hJ (b := decide (f.1 ∈ apart)) rfl ?_ (fun h => ?_) (fun h => ?_)
    · simp only [bin, op, evF_comp, evF_pair, evF_const, Fact.obj, evF_sel, List.getElem?_cons_zero, Option.bind_some,
        Nat.sub_self, evF_prim]
      exact member_atoms _ _
    · have h := of_decide_eq_true h
      rw [cellName, ite_eq_left h]
      have second : J.R (.sel 3) f.obj (.a (f.2[1]?.getD "")) := by
        refine .pure hJ rfl ?_
        rw [Fact.obj, evF_sel]
        have := wide h
        simp [List.getElem?_eq_getElem this]
      exact .comp hJ (.pair hJ (.const hJ) (.cons hJ (.const hJ) (.cons hJ type (.cons hJ (.const hJ) (.cons hJ second (.nil hJ))))))
        (implode_run hJ "" [p, f.1, " ", f.2[1]?.getD ""])
    · rw [cellName, ite_eq_right (of_decide_eq_false h)]; exact plain
where
  member_atoms (x : String) (xs : List String) : prim "member" (.q [.a x, .q (xs.map .a)]) = some (tv (decide (x ∈ xs))) := by
    rw [prim_member, any_beq_atoms]

/-- The facts of one name, in their order. -/
def under (cell : Fact → String) (D : List Fact) (n : String) : List Fact := D.filter (cell · == n)

/-- The runs of neighbours of one name, each as its name and its facts. -/
def groupsO (cell : Fact → String) (D : List Fact) : List (String × List Fact) :=
  (DS.runsL (fun a b => cell a == cell b) D).map fun r => ((r.head?.map cell).getD "", r)
def groupO (g : String × List Fact) : Obj := .q [.a g.1, popObj g.2]

omit hJ in
theorem groups_under (cell : Fact → String) (D : List Fact) (n : String) :
    (((groupsO cell D).filter (·.1 == n)).map (·.2)).flatten = under cell D n := by
  rw [under, ← runs_of cell n D, groupsO, List.filter_map, List.map_map]
  congr 1
  simp only [Function.comp_def, List.map_id']
  refine List.filter_congr fun r hr => ?_
  have := (runsL_ne _ D r hr).1
  cases r with
  | nil => exact absurd rfl this
  | cons f fs => simp

omit hJ in
theorem groups_len (cell : Fact → String) (D : List Fact) : (groupsO cell D).length ≤ D.length := by
  rw [groupsO, List.length_map]; exact runsL_length _ D

omit hJ in
/-- A filter over things written as objects, by a test decided of each. -/
theorem filter_enc {α : Type} {f : Form} {enc : α → Obj} (q : α → Bool) {xs : List α}
    (h : ∀ a ∈ xs, evF f (enc a) = some (tv (q a))) : evF (.filter f) (.q (xs.map enc)) = some (.q ((xs.filter q).map enc)) := by
  rw [evF_filter _ _ (by intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; rw [h a ha]; rfl), List.filter_map]
  congr 3
  exact List.filter_congr fun a ha => by simp only [Function.comp_apply, h a ha, holds_tv]

omit hJ in
/-- A name's facts, looked for among the groups. -/
private theorem scanned_ev (gs : List (String × List Fact)) (n : String) :
    evF (.comp (.prim "concat") (.comp (.alpha (.comp (.sel 2) (.sel 2)))
      (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))) (.prim "distl"))))
      (.q [.a n, .q (gs.map groupO)]) = some (popObj (((gs.filter (·.1 == n)).map (·.2)).flatten)) := by
  have tests : evF (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))) (.q (gs.map fun g => Obj.q [Obj.a n, groupO g])) =
      some (.q ((gs.filter (·.1 == n)).map fun g => Obj.q [Obj.a n, groupO g])) :=
    filter_enc (fun g : String × List Fact => g.1 == n) fun g _ => by
      show prim "eq" (.q [Obj.a n, Obj.a g.1]) = _
      rw [prim_eq]
      congr 2
      simp only [Obj.beq]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact eq_comm
  rw [evF_comp, evF_comp, evF_comp, evF_prim, prim_distl, Option.bind_some, List.map_map]
  rw [show ((fun z => Obj.q [Obj.a n, z]) ∘ groupO) = fun g => Obj.q [Obj.a n, groupO g] from rfl, tests, Option.bind_some,
    Reach.each_ev (out := fun g : String × List Fact => popObj g.2) fun g _ => rfl, Option.bind_some, evF_prim]
  have := ofIt_run.prim_concat_pops ((gs.filter (·.1 == n)).map (·.2))
  rwa [List.map_map] at this

omit hJ in
private theorem kept_len {α : Type} [DecidableEq α] : ∀ xs : List α, (ddS xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have := kept_len xs
    rw [ddS]
    split <;> simp only [List.length_cons] <;> omega

omit hJ in
private theorem once_of {α : Type} [DecidableEq α] : ∀ {xs : List α}, (ddS xs).length = xs.length → ddS xs = xs ∧ xs.Nodup
  | [], _ => ⟨rfl, List.nodup_nil⟩
  | x :: xs, h => by
    have le : (ddS xs).length ≤ xs.length := kept_len xs
    rw [ddS] at h ⊢
    split at h
    · simp only [List.length_cons] at h; omega
    · rename_i hx
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨h1, h2⟩ := once_of h
      rw [ite_eq_right hx, h1]
      exact ⟨rfl, List.nodup_cons.mpr ⟨hx, h2⟩⟩

omit hJ in
private theorem only_group : ∀ {G : List (String × List Fact)}, (G.map (·.1)).Nodup → ∀ g ∈ G, G.filter (·.1 == g.1) = [g]
  | [], _, g, hg => by cases hg
  | h :: G, nd, g, hg => by
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [List.filter_cons, ite_eq_left (by simp), List.filter_eq_nil_iff.mpr]
      intro k hk e
      exact hn (List.mem_map.mpr ⟨k, hk, by simpa using e⟩)
    · rw [List.filter_cons, ite_eq_right, only_group nd g hg]
      intro e
      exact hn (List.mem_map.mpr ⟨g, hg, (by simpa using e : h.1 = g.1).symm⟩)

/-- What the definitions the facts name say of them, each given its own facts. -/
theorem callO_run {apart : List String} {p : String} {D : List Fact} {M : Obj}
    {out : String → List Obj} (few : D.length < 2 ^ 61) (wide : ∀ f ∈ D, f.1 ∈ apart → 1 < f.2.length)
    (say : ∀ f ∈ D, J.C (cellName apart p f)
      (.q [popObj (under (cellName apart p) D (cellName apart p f)), M]) (.q (out (cellName apart p f)))) :
    J.R (callF apart p) (.q [popObj D, M]) (.q (((ddS ((groupsO (cellName apart p) D).map (·.1)))).flatMap out)) := by
  have self : ∀ {x : Obj}, J.R (.prim "id") x x := .pure hJ rfl (by rw [evF_prim, prim_id])
  generalize hc : cellName apart p = cell at *
  -- the groups
  have named : J.R (each (.pair (cellF apart p) (.prim "id")) (.sel 1)) (.q [popObj D, M])
      (.q (D.map fun f => .q [.a (cell f), f.obj])) :=
    .comp hJ (.pure hJ rfl rfl) (.each hJ fun f hf => .pair hJ (hc ▸ cellF_run hJ p (wide f hf)) self)
  have runs := Calc.R.comp hJ named (runs_run hJ cell Fact.obj D few)
  have groups : J.R (each (.pair (.comp (.sel 1) (.sel 1)) (each (.sel 2) (.prim "id")))
      (op "rmap:runs" (each (.pair (cellF apart p) (.prim "id")) (.sel 1)))) (.q [popObj D, M])
      (.q ((groupsO cell D).map groupO)) := by
    rw [groupsO, List.map_map]
    refine .comp hJ runs (.each hJ fun r hr => ?_)
    have ne := (runsL_ne _ D r hr).1
    cases r with
    | nil => exact absurd rfl ne
    | cons f fs => exact .pair hJ (.pure hJ rfl rfl) (.comp hJ self (.each hJ fun g _ => .pure hJ rfl rfl))
  -- each name with its facts
  let names := ddS ((groupsO cell D).map (·.1))
  let all := names.map fun n => (n, under cell D n)
  have namesR : J.R (.pair (op "dedup" (each (.sel 1) (.prim "id"))) (.prim "id")) (.q ((groupsO cell D).map groupO))
      (.q [.q (names.map .a), .q ((groupsO cell D).map groupO)]) := by
    refine .pair hJ ?_ self
    have ns : J.R (each (.sel 1) (.prim "id")) (.q ((groupsO cell D).map groupO)) (.q (((groupsO cell D).map (·.1)).map .a)) := by
      rw [List.map_map]; exact .comp hJ self (.each hJ fun g _ => .pure hJ rfl rfl)
    have := Calc.R.dedup hJ ns (by have := groups_len cell D; simp; omega)
    rw [dedupL_atoms] at this
    exact this
  let G := groupsO cell D
  have facts : ∀ n, (((G.filter (·.1 == n)).map (·.2))).flatten = under cell D n := groups_under cell D
  have gathered : J.R (.cond (bin "eq" (op "length" (.sel 1)) (op "length" (.sel 2))) (.sel 2)
      (.cond (bin "gt" (op "length" (.sel 2)) (.const (.n 32)))
        (.comp (.alpha (.pair (.sel 1) (op "concat" (each (.sel 2) (.prim "theta:at_key")))))
          (bin "distr" (.sel 1) (op "theta:keyed" (.pair (.const (.n 1)) (.sel 2)))))
        (.comp (.alpha (.pair (.sel 1) (op "concat" (each (.comp (.sel 2) (.sel 2))
          (.comp (.filter (bin "eq" (.sel 1) (.comp (.sel 1) (.sel 2)))) (.prim "distl")))))) (.prim "distr"))))
      (.q [.q (names.map .a), .q (G.map groupO)]) (.q (all.map groupO)) := by
    refine .when hJ (b := names.length == G.length) rfl ?_ (fun h => ?_) fun _ => ?_
    · simp only [bin, op, evF_comp, evF_pair, sel1, sel2, Option.bind_some, evF_prim, prim_length, prim_eq, List.length_map, Obj.beq]
    · obtain ⟨h1, h2⟩ := once_of (xs := G.map (·.1)) (by simpa [names] using h)
      refine .pure hJ rfl ?_
      rw [sel2]
      congr 2
      show G.map groupO = (names.map fun n => (n, under cell D n)).map groupO
      rw [show names = G.map (·.1) from h1, List.map_map, List.map_map]
      refine List.map_congr_left fun g hg => ?_
      simp only [Function.comp_apply]
      rw [← facts g.1, only_group h2 g hg]
      simp
    · refine .when hJ (b := decide (32 < G.length)) rfl ?_ (fun _ => ?_) fun _ => ?_
      · simp only [bin, op, evF_comp, evF_pair, sel2, evF_const, Option.bind_some, evF_prim, prim_length, List.length_map]
        rfl
      · refine .pure hJ rfl ?_
        have small : G.length < 2 ^ 62 := Nat.lt_of_le_of_lt (groups_len cell D) (by omega)
        have index : evF (bin "distr" (.sel 1) (op "theta:keyed" (.pair (.const (.n 1)) (.sel 2)))) (.q [.q (names.map .a), .q (G.map groupO)]) =
            some (.q (names.map fun n => Obj.q [Obj.a n, Sql.keyed (G.map groupO)])) := by
          obtain ⟨ix, hix, _⟩ := Keyed.keyed_find (G.map groupO)
            (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using small)
          simp only [bin, op, evF_comp, evF_pair, sel1, sel2, evF_const, Option.bind_some, evF_prim]
          rw [show prim "theta:keyed" _ = keyedP _ from rfl, hix, Option.bind_some, Option.bind_some, evF_prim, prim_distr, List.map_map, Sql.keyed, hix]
          rfl
        rw [evF_comp, index, Option.bind_some, Reach.each_ev (out := fun n => groupO (n, under cell D n)) fun n _ => ?_]
        · rw [List.map_map]; rfl
        · have found := Reach.keyed_find G (fun g => .a g.1) (fun g => [popObj g.2]) small (.a n)
          have same : (G.filter fun g => Obj.beq (.a g.1) (.a n)) = G.filter (·.1 == n) := List.filter_congr fun g _ => by simp [Obj.beq]
          rw [same] at found
          have cat := ofIt_run.prim_concat_pops ((G.filter (·.1 == n)).map (·.2))
          rw [facts n, List.map_map] at cat
          rw [evF_pair, sel1, Option.bind_some, op, each, evF_comp, evF_comp, evF_prim,
            show prim "theta:at_key" (.q [Obj.a n, Sql.keyed (G.map groupO)]) = _ from found, Option.bind_some,
            Reach.each_ev (out := fun g : String × List Fact => popObj g.2) fun g _ => rfl, Option.bind_some, evF_prim]
          exact (congrArg (fun z => z.bind fun v => some (Obj.q [Obj.a n, v])) cat).trans rfl
      · refine .pure hJ rfl ?_
        rw [evF_comp, evF_prim, prim_distr, Option.bind_some, List.map_map]
        rw [Reach.each_ev (enc := (fun y => Obj.q [y, .q (G.map groupO)]) ∘ Obj.a) (out := fun n => groupO (n, under cell D n)) fun n _ => ?_]
        · rw [List.map_map]; rfl
        · rw [evF_pair, Function.comp_apply, sel1, Option.bind_some]
          have := scanned_ev G n
          rw [facts n] at this
          exact (congrArg (fun z => z.bind fun v => some (Obj.q [Obj.a n, v])) this).trans rfl
  -- what each says
  have one : ∀ n ∈ names, J.R (.comp (.prim "apply") (.pair (.comp (.sel 1) (.sel 1)) (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
      (.q [groupO (n, under cell D n), M]) (.q (out n)) := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ D, cell f = n := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (mem_ddS.mp hn)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      have ne := runsL_ne _ D r hr
      cases r with
      | nil => exact absurd rfl ne.1
      | cons f fs => exact ⟨f, ne.2 f List.mem_cons_self, rfl⟩
    refine .comp hJ (u := .q [.a (cell f), .q [popObj (under cell D (cell f)), M]]) (.pure hJ rfl rfl) ?_
    exact hJ.apply (say f hf)
  show J.R (.cond (op "null" (.sel 1)) nilF (op "concat" (each _ (op "distr" (.pair (.comp _ (.comp _ _)) (.sel 2)))))) _ _
  refine .when hJ (b := D.isEmpty) rfl (by cases D <;> rfl) (fun he => ?_) fun _ => ?_
  · obtain rfl := List.isEmpty_iff.mp he
    exact .const hJ
  · refine .op hJ rfl (.comp hJ (.op hJ rfl (.pair hJ (.comp hJ (.comp hJ groups namesR) gathered) (.pure hJ rfl rfl)) (prim_distr _ _)) ?_)
      (u := .q (names.map fun n => .q (out n))) ?_
    · rw [List.map_map, List.map_map]
      exact .each hJ one
    · have := prim_concat (names.map out)
      rwa [List.map_map, ← List.flatMap_def] at this

/-- The same where they say facts. -/
theorem callF_run {apart : List String} {p : String} {D : List Fact} {M : Obj}
    {out : String → List Fact} (few : D.length < 2 ^ 61) (wide : ∀ f ∈ D, f.1 ∈ apart → 1 < f.2.length)
    (say : ∀ f ∈ D, J.C (cellName apart p f)
      (.q [popObj (under (cellName apart p) D (cellName apart p f)), M]) (popObj (out (cellName apart p f)))) :
    J.R (callF apart p) (.q [popObj D, M]) (popObj (((ddS ((groupsO (cellName apart p) D).map (·.1)))).flatMap out)) := by
  have := callO_run hJ (out := fun n => (out n).map Fact.obj) few wide say
  rwa [← List.map_flatMap] at this

/-! ## Facts as sets, by the forms that a level is written in -/

omit hJ in
theorem ddS_filter {α : Type} [DecidableEq α] (p : α → Bool) : ∀ xs : List α, ddS (xs.filter p) = (ddS xs).filter p
  | [] => rfl
  | x :: xs => by
    have ih := ddS_filter p xs
    by_cases hp : p x = true
    · rw [List.filter_cons, ite_eq_left hp, ddS, ddS, ih]
      by_cases hx : x ∈ xs
      · rw [ite_eq_left (List.mem_filter.mpr ⟨hx, hp⟩), ite_eq_left hx]
      · rw [ite_eq_right (fun h => hx (List.mem_filter.mp h).1), ite_eq_right hx, List.filter_cons, ite_eq_left hp]
    · rw [List.filter_cons, ite_eq_right hp, ddS, ih]
      split
      · rfl
      · rw [List.filter_cons, ite_eq_right hp]

theorem uniq_run {x : Form} {o : Obj} {L : List Fact} (few : L.length < 2 ^ 61) (h : J.R x o (popObj L)) :
    J.R (op "dedup" x) o (popObj (ddS L)) := by
  have := Calc.R.dedup hJ h (by simpa using (by omega : L.length < 2 ^ 62))
  rwa [dedupL_emb obj_beq_eq L] at this

theorem minus_run {x y : Form} {o : Obj} {L M : List Fact} (hx : J.R x o (popObj L)) (hy : J.R y o (popObj M)) :
    J.R (.comp diffF (.pair x y)) o (popObj (L.filter fun f => !decide (f ∈ M))) :=
  .comp hJ (.pair hJ hx hy) (.pure hJ diffF_noDedup (diffF_facts L M))

theorem join_run {x y : Form} {o : Obj} {L M : List Fact} (hx : J.R x o (popObj L)) (hy : J.R y o (popObj M)) :
    J.R (bin "concat" x y) o (popObj (L ++ M)) :=
  .bin hJ rfl hx hy (by simpa using ofIt_run.prim_concat_pops [L, M])

theorem cat3_run {x y z : Form} {o : Obj} {L M N : List Fact} (hx : J.R x o (popObj L)) (hy : J.R y o (popObj M))
    (hz : J.R z o (popObj N)) : J.R (Core.catF [x, y, z]) o (popObj (L ++ (M ++ N))) := by
  have := join_run hJ hx (join_run hJ hy (join_run hJ hz (.const hJ (o := popObj []))))
  rwa [List.append_nil] at this

theorem ifAny_run {x f : Form} {o : Obj} {L M : List Fact} (hu : x.usesDedup = false) (hx : evF x o = some (popObj L))
    (he : L = [] → M = []) (hf : L ≠ [] → J.R f o (popObj M)) :
    J.R (.cond (op "null" x) nilF f) o (popObj M) := by
  refine .when hJ (b := L.isEmpty) ?_ ?_ (fun h => ?_) fun h => hf (by rintro rfl; cases h)
  · simpa [op, Form.usesDedup] using hu
  · simp only [op, evF_comp, hx, Option.bind_some, evF_prim]; cases L <;> rfl
  · rw [he (List.isEmpty_iff.mp h)]; exact .const hJ

/-! ## Rounds from what is new -/

omit hJ in
/-- Whether the rounds of a step are over after n of them. -/
def Over (step : List Fact → List Fact → List Fact) : Nat → List Fact → List Fact → Prop
  | 0, _, new => new = []
  | n + 1, acc, new => new = [] ∨ Over step n (acc ++ fresh step acc new) (fresh step acc new)

omit hJ in
theorem rounds_over {step : List Fact → List Fact → List Fact} : ∀ (n : Nat) (acc new : List Fact), Over step n acc new →
    ∀ m, n ≤ m → rounds step m acc new = rounds step n acc new
  | 0, acc, _, h, m, _ => by obtain rfl := h; cases m <;> simp [rounds]
  | n + 1, acc, new, h, m + 1, hm => by
    unfold rounds
    split
    · rfl
    · rename_i he
      exact rounds_over n _ _ (h.resolve_left fun e => he (by simp [e])) m (by omega)

/-- Over ⟨facts held, new ones, a, b⟩: a loop whose body adds what a step draws, each new one once, holds at its end
what the rounds of the step do. -/
theorem whileNew_run {f : Form} {a b : Obj} {step : List Fact → List Fact → List Fact} {I : List Fact → List Fact → Prop}
    (body : ∀ acc new, I acc new → J.R f (.q [popObj acc, popObj new, a, b])
      (.q [popObj (acc ++ fresh step acc new), popObj (fresh step acc new), a, b]))
    (keep : ∀ acc new, I acc new → I (acc ++ fresh step acc new) (fresh step acc new))
    (small : ∀ acc new, I acc new → J.small (.q [popObj acc, popObj new, a, b])) :
    ∀ (n : Nat) (acc new : List Fact), Over step n acc new → I acc new →
      ∃ m, m ≤ n ∧ Rounds J (someAt 2) f m (.q [popObj acc, popObj new, a, b]) (.q [popObj (rounds step n acc new), popObj [], a, b])
  | 0, acc, new, h, hi => by
    obtain rfl := h
    exact ⟨0, Nat.le_refl _, .stop rfl (small _ _ hi)⟩
  | n + 1, acc, [], h, hi => ⟨0, Nat.zero_le _, .stop rfl (small _ _ hi)⟩
  | n + 1, acc, x :: xs, h, hi => by
    obtain ⟨m, hm, r⟩ := whileNew_run body keep small n _ _ (h.resolve_left (List.cons_ne_nil _ _)) (keep _ _ hi)
    exact ⟨m + 1, Nat.succ_le_succ hm, .step rfl (small _ _ hi) (body _ _ hi) r⟩

/-! ## The state after -/

theorem stateF_run {d l g : Form} {x db : Obj} {lost gained : List Fact} (fewL : lost.length < 2 ^ 61) (fewG : gained.length < 2 ^ 61)
    (hdb : J.R d x db) (hl : J.R l x (popObj lost)) (hg : J.R g x (popObj gained)) :
    J.R (stateF d l g) x (stateO db lost gained) := by
  refine .comp hJ (u := .q [db, popObj lost, popObj gained]) (.cons hJ hdb (.cons hJ hl (.cons hJ hg (.nil hJ)))) ?_
  exact .cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
    (.cons hJ (.comp hJ (.pure hJ rfl rfl) (byTypeF_run hJ fewL))
      (.cons hJ (.comp hJ (.pure hJ rfl rfl) (byTypeF_run hJ fewG)) (.nil hJ)))))

theorem shiftF_run {db : Obj} {lost gained L G : List Fact} (fewL : (lost ++ L).length < 2 ^ 61)
    (fewG : gained.length + G.length < 2 ^ 61) :
    J.R shiftF (.q [stateO db lost gained, popObj L, popObj G]) (stateO db (lost ++ L) (gainedOf gained L G)) := by
  refine stateF_run hJ fewL ?_ (.pure hJ rfl rfl) (join_run hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl)) ?_
  · have := List.length_filter_le (fun f => !decide (f ∈ L)) gained
    simp only [gainedOf, List.length_append]; omega
  refine join_run hJ (L := gained.filter fun f => !decide (f ∈ L)) ?_ (.pure hJ rfl rfl)
  refine .when hJ (b := L.isEmpty) rfl (by cases L <;> rfl) (fun he => ?_) fun _ => ?_
  · obtain rfl := List.isEmpty_iff.mp he
    rw [(List.filter_eq_self (p := fun f => !decide (f ∈ ([] : List Fact)))).mpr (by simp)]
    exact .pure hJ rfl rfl
  · exact minus_run hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl)

/-! ## What a level doubts, and what it gives -/

omit hJ in
private theorem once_nodup {α : Type} [DecidableEq α] : ∀ {xs : List α}, xs.Nodup → ddS xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    rw [ddS, once_nodup h]
    simp [hx]

omit hJ in
theorem less_fresh (step : List Fact → List Fact → List Fact) (acc new : List Fact) :
    ddS ((step acc new).filter fun f => !decide (f ∈ acc)) = fresh step acc new :=
  congrArg ddS (List.filter_congr fun _ _ => congrArg not (decide_eq_decide.mpr Iff.rfl))

/-- What the definitions of a family, asked with more beside the facts, conclude of facts of U. B bounds how many facts a
change can reach, so what is asked is at most some times as long, and the answers are to fit in a sequence. -/
def Calls (J : Calc) (B : Nat) (apart : List String) (p : String) (M : Obj) (U O : List Fact) (call : List Fact → List Fact) : Prop :=
  ∀ D, D.length < 32 * B → (∀ f ∈ D, f ∈ U) →
    J.R (callF apart p) (.q [popObj D, M]) (popObj (call D)) ∧ (call D).length < 2 ^ 57 ∧ ∀ f ∈ call D, f ∈ O

section
variable {B : Nat} (top : B ≤ 2 ^ 56)

theorem doubtF_run {apart : List String} {U acc new : List Fact} {stage state : Obj} {call : List Fact → List Fact}
    (h : Calls J B apart "from " (.q [stage, state]) U U call) (few : new.length < 32 * B) (hU : ∀ f ∈ new, f ∈ U) :
    J.R (doubtF apart) (.q [popObj acc, popObj new, stage, state])
      (.q [popObj (acc ++ fresh (fun _ D => call D) acc new), popObj (fresh (fun _ D => call D) acc new), stage, state]) := by
  obtain ⟨h, fewC, inU⟩ := h new few hU
  have calls : J.R (.comp (callF apart "from ") (.pair (.sel 2) (.pair (.sel 3) (.sel 4))))
      (.q [popObj acc, popObj new, stage, state]) (popObj (call new)) := .comp hJ (.pure hJ rfl rfl) h
  have more := minus_run hJ (uniq_run hJ (by omega) calls) (.pure hJ (f := .sel 1) (v := popObj acc) rfl rfl)
  rw [← ddS_filter, less_fresh (fun _ D => call D) acc new] at more
  refine .comp hJ (u := .q [popObj acc, popObj new, stage, state, popObj (fresh (fun _ D => call D) acc new)])
    (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
      (.cons hJ more (.nil hJ)))))) ?_
  exact .cons hJ (join_run hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl)) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
    (.cons hJ (.pure hJ rfl rfl) (.nil hJ))))

/-- Over ⟨facts, state⟩: the facts that the state does not hold, where the definitions that say which it does (held)
answer so. -/
theorem newF_run {apart : List String} {state : Obj} {L U : List Fact} {held : List Fact → List Fact}
    (h : Calls J B apart "held " state U U held) (few : L.length < 32 * B) (hU : ∀ f ∈ L, f ∈ U) :
    J.R (newF apart) (.q [popObj L, state]) (popObj (L.filter fun f => !decide (f ∈ held L))) := by
  exact ifAny_run hJ (L := L) rfl rfl (by rintro rfl; rfl) fun _ =>
    minus_run hJ (.pure hJ rfl rfl) (h L few hU).1

theorem gainF_run {apart : List String} {U acc new : List Fact} {stage db : Obj} {lost gained : List Fact}
    {call held : List Fact → List Fact → List Fact} (fewL : lost.length < 2 ^ 61) (fewG : gained.length + acc.length < 2 ^ 61)
    (h : Calls J B apart "from " (.q [stage, stateO db lost (gained ++ acc)]) U U (call acc))
    (hh : Calls J B apart "held " (stateO db lost (gained ++ acc)) U U (held acc))
    (fewU : U.length < B) (few : new.length < 32 * B) (hU : ∀ f ∈ new, f ∈ U)
    (has : ∀ f ∈ call acc new, f ∈ acc → f ∈ held acc (ddS (call acc new))) :
    J.R (gainF apart) (.q [popObj acc, popObj new, stage, stateO db lost gained])
      (.q [popObj (acc ++ fresh (gives call held) acc new), popObj (fresh (gives call held) acc new), stage, stateO db lost gained]) := by
  obtain ⟨h, fewC, inU⟩ := h new few hU
  have fewD := Nat.lt_of_le_of_lt (kept_len (call acc new)) fewC
  have now : J.R (.comp shiftF (Core.listF [.sel 4, nilF, .sel 1])) (.q [popObj acc, popObj new, stage, stateO db lost gained])
      (stateO db lost (gained ++ acc)) := by
    have := shiftF_run hJ (db := db) (lost := lost) (gained := gained) (L := []) (G := acc) (by simpa using fewL) fewG
    rw [List.append_nil, gainedOf, (List.filter_eq_self (p := fun f => !decide (f ∈ ([] : List Fact)))).mpr (by simp)] at this
    exact .comp hJ (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.const hJ) (.cons hJ (.pure hJ rfl rfl) (.nil hJ)))) this
  have fewN : (ddS (call acc new)).length < B :=
    Nat.lt_of_le_of_lt ((nodup_ddS _).length_le_of_subset fun f hf => inU f (mem_ddS.mp hf)) fewU
  have more := newF_run hJ hh (L := ddS (call acc new)) (by omega) fun f hf => inU f (mem_ddS.mp hf)
  have same : (ddS (call acc new)).filter (fun f => !decide (f ∈ held acc (ddS (call acc new)))) = fresh (gives call held) acc new := by
    rw [← less_fresh, ddS_filter, gives, ddS_filter, once_nodup (nodup_ddS _), List.filter_filter]
    refine List.filter_congr fun f hf => ?_
    have := has f (mem_ddS.mp hf)
    by_cases h1 : f ∈ held acc (ddS (call acc new)) <;> by_cases h2 : f ∈ acc <;> simp_all
  rw [same] at more
  have found : J.R (.comp (.comp (newF apart) (.pair (op "dedup" (.comp (callF apart "from ") (.pair (.sel 1) (.sel 2))))
      (.comp (.sel 2) (.sel 2)))) (.pair (.sel 2) (.pair (.sel 3) (.comp shiftF (Core.listF [.sel 4, nilF, .sel 1])))))
      (.q [popObj acc, popObj new, stage, stateO db lost gained]) (popObj (fresh (gives call held) acc new)) := by
    refine .comp hJ (u := .q [popObj new, .q [stage, stateO db lost (gained ++ acc)]])
      (.pair hJ (.pure hJ rfl rfl) (.pair hJ (.pure hJ rfl rfl) now)) ?_
    refine .comp hJ (u := .q [popObj (ddS (call acc new)), stateO db lost (gained ++ acc)]) ?_ more
    exact .pair hJ (uniq_run hJ (by omega) (.comp hJ (.pure hJ rfl rfl) h)) (.pure hJ rfl rfl)
  refine .comp hJ (u := .q [popObj acc, popObj new, stage, stateO db lost gained, popObj (fresh (gives call held) acc new)])
    (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
      (.cons hJ found (.nil hJ)))))) ?_
  exact .cons hJ (join_run hJ (.pure hJ rfl rfl) (.pure hJ rfl rfl)) (.cons hJ (.pure hJ rfl rfl) (.cons hJ (.pure hJ rfl rfl)
    (.cons hJ (.pure hJ rfl rfl) (.nil hJ))))

/-! ## A level -/

/-- A sequence with more after it, which forms answer of it. -/
theorem more_run {fs : List Form} {vs xs : List Obj} (n : Nat) (hn : xs.length = n) (h : J.R (Core.listF fs) (.q xs) (.q vs)) :
    J.R (Core.listF (((List.range n).map fun i => Form.sel (i + 1)) ++ fs)) (.q xs) (.q (xs ++ vs)) := by
  subst hn
  have go : ∀ (ys zs : List Obj), zs ++ ys = xs →
      J.R (Core.listF (((List.range' zs.length ys.length).map fun i => Form.sel (i + 1)) ++ fs)) (.q xs) (.q (ys ++ vs)) := by
    intro ys
    induction ys with
    | nil => exact fun zs _ => h
    | cons y ys ih =>
      intro zs e
      refine .cons hJ (.pure hJ rfl ?_) ?_
      · rw [evF_sel, Nat.add_sub_cancel, ← e]; simp
      · have := ih (zs ++ [y]) (by simpa using e)
        simpa [List.length_append] using this
  have := go xs [] rfl
  rwa [List.length_nil, ← List.range_eq_range'] at this

theorem one_more {f : Form} {v : Obj} {xs : List Obj} (n : Nat) (hn : xs.length = n) (h : J.R f (.q xs) v) :
    J.R (Core.listF (((List.range n).map fun i => Form.sel (i + 1)) ++ [f])) (.q xs) (.q (xs ++ [v])) :=
  more_run hJ n hn (.cons hJ h (.nil hJ))

/-- The loops of a level may hold what they come to hold: facts that can be reached, in a state of the database. -/
def Loops (J : Calc) (B : Nat) (db : Obj) (U : List Fact) (lim : Nat) : Prop :=
  ∀ acc new : List Fact, ∀ s : Nat, ∀ S : St, s < lim → acc.length < B → new.length < B → (∀ f ∈ acc, f ∈ U) → (∀ f ∈ new, f ∈ U) →
    S.1.length < 32 * B → S.2.length < 32 * B → (∀ f ∈ S.1, f ∈ U) → (∀ f ∈ S.2, f ∈ U) →
    J.small (.q [popObj acc, popObj new, .n s, stateO db S.1 S.2])

/-- The definitions answer so, over states of a database. -/
structure Answers (J : Calc) (B : Nat) (apart : List String) (db : Obj) (U W : List Fact) (A : Family) : Prop where
  froms : ∀ s, 4 ≤ s → ∀ S : St, S.1.length < 32 * B → S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U) → Calls J B apart "from " (.q [.n s, stateO db S.1 S.2]) U (if s % 2 = 0 then W else U) (A.froms s S)
  against : ∀ s, 4 ≤ s → ∀ S : St, S.1.length < 32 * B → S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U) → Calls J B apart "against " (.q [.n s, stateO db S.1 S.2]) U (if s % 2 = 0 then W else U) (A.against s S)
  again : ∀ S, S.1.length < 32 * B → S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U) → Calls J B apart "again " (stateO db S.1 S.2) U U (A.again S)
  held : ∀ S, S.1.length < 32 * B → S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U) → Calls J B apart "held " (stateO db S.1 S.2) U U (A.held S)
  fold : ∀ S, S.1.length < 32 * B → S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U) → Calls J B [] "" (stateO db S.1 S.2) W U (A.fold S)
  has : ∀ S D f, f ∈ D → f ∈ S.2 → f ∈ A.held S D
  /-- No more facts are held than are asked of. -/
  fewer : ∀ S D, D.length < 32 * B → (A.held S D).length ≤ D.length

omit hJ in
theorem Answers.fromsE {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s)
    (e : s % 2 = 0) (S : St) (a : S.1.length < 32 * B) (b : S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U)) :
    Calls J B apart "from " (.q [.n s, stateO db S.1 S.2]) U W (A.froms s S) := by
  have := h.froms s hs S a b
  rwa [ite_eq_left e] at this

omit hJ in
theorem Answers.fromsO {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s)
    (e : s % 2 = 1) (S : St) (a : S.1.length < 32 * B) (b : S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U)) :
    Calls J B apart "from " (.q [.n s, stateO db S.1 S.2]) U U (A.froms s S) := by
  have := h.froms s hs S a b
  rwa [ite_eq_right (by omega)] at this

omit hJ in
theorem Answers.againstE {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s)
    (e : s % 2 = 0) (S : St) (a : S.1.length < 32 * B) (b : S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U)) :
    Calls J B apart "against " (.q [.n s, stateO db S.1 S.2]) U W (A.against s S) := by
  have := h.against s hs S a b
  rwa [ite_eq_left e] at this

omit hJ in
theorem Answers.againstO {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s)
    (e : s % 2 = 1) (S : St) (a : S.1.length < 32 * B) (b : S.2.length < 32 * B ∧ (∀ x ∈ S.2, x ∈ U)) :
    Calls J B apart "against " (.q [.n s, stateO db S.1 S.2]) U U (A.against s S) := by
  have := h.against s hs S a b
  rwa [ite_eq_right (by omega)] at this

theorem doubtsF_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s) {S : St}
    {L G : List Fact} (fewS : S.1.length < 32 * B) (fewS' : S.2.length < 32 * B ∧ ∀ x ∈ S.2, x ∈ U) (fewL : L.length < 32 * B) (fewG : G.length < 32 * B)
    (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U) :
    J.R (doubtsF apart) (.q [popObj L, popObj G, .n s, stateO db S.1 S.2]) (popObj (A.doubts s S L G)) := by
  exact join_run hJ (.comp hJ (.pure hJ rfl rfl) (h.froms s hs S fewS fewS' L fewL hL).1)
    (.comp hJ (.pure hJ rfl rfl) (h.against s hs S fewS fewS' G fewG hG).1)

theorem givesF_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A) {s : Nat} (hs : 4 ≤ s) {S : St}
    {L G : List Fact} (fewS : S.1.length < 32 * B) (fewS' : S.2.length < 32 * B ∧ ∀ x ∈ S.2, x ∈ U) (fewL : L.length < 32 * B) (fewG : G.length < 32 * B)
    (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U) :
    J.R (givesF apart) (.q [popObj L, popObj G, .n s, stateO db S.1 S.2]) (popObj (A.draws s S L G)) :=
  .comp hJ (.pure hJ rfl rfl) (doubtsF_run hJ h hs fewS fewS' fewG fewL hG hL)

omit hJ in
theorem Calls.nil (hJ : Steady J) {apart : List String} {p : String} {M : Obj} {U O : List Fact} {call : List Fact → List Fact}
    (pos : 0 < B) (h : Calls J B apart p M U O call) : call [] = [] := by
  have h1 := (h [] (by simpa using pos) (by simp)).1
  have h2 : J.R (callF apart p) (.q [popObj [], M]) (popObj []) :=
    .when hJ (b := true) rfl rfl (fun _ => .const hJ) fun h => nomatch h
  have e := hJ.same h1 h2
  simpa [popObj, toV_q] using e

omit hJ in
theorem len_le {L U : List Fact} (nd : L.Nodup) (h : ∀ f ∈ L, f ∈ U) : L.length ≤ U.length :=
  nd.length_le_of_subset h

/-- What a round of a level starts from: facts each once, of the finitely many that can be reached, the new ones among
them. -/
def Kept (U acc new : List Fact) : Prop := (∀ f ∈ acc, f ∈ U) ∧ acc.Nodup ∧ (∀ f ∈ new, f ∈ acc) ∧ new.Nodup

omit hJ in
theorem Kept.next {U acc new : List Fact} {step : List Fact → List Fact → List Fact} (h : Kept U acc new)
    (hs : ∀ f ∈ step acc new, f ∈ U) : Kept U (acc ++ fresh step acc new) (fresh step acc new) := by
  have nd : (fresh step acc new).Nodup := nodup_ddS _
  refine ⟨fun f hf => ?_, List.nodup_append.mpr ⟨h.2.1, nd, ?_⟩, fun f hf => List.mem_append_right _ hf, nd⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact h.1 f hf
    · exact hs f (mem_fresh.mp hf).1
  · rintro a ha b hb rfl
    exact (mem_fresh.mp hb).2 ha

omit hJ in
theorem Kept.rounds {U : List Fact} {step : List Fact → List Fact → List Fact}
    (hs : ∀ acc new, Kept U acc new → ∀ f ∈ step acc new, f ∈ U) : ∀ (n : Nat) (acc new : List Fact), Kept U acc new →
      (∀ f ∈ rounds step n acc new, f ∈ U) ∧ (Change.rounds step n acc new).Nodup
  | 0, _, _, h => ⟨h.1, h.2.1⟩
  | n + 1, acc, new, h => by
    unfold Change.rounds
    split
    · exact ⟨h.1, h.2.1⟩
    · exact Kept.rounds hs n _ _ (h.next (hs _ _ h))

omit hJ in
/-- Rounds from facts of a finite set are over once each of it has had one. -/
theorem Kept.over {U : List Fact} {step : List Fact → List Fact → List Fact}
    (hs : ∀ acc new, Kept U acc new → ∀ f ∈ step acc new, f ∈ U) : ∀ (n : Nat) (acc new : List Fact), Kept U acc new →
      U.length < n + acc.length → Over step n acc new
  | 0, acc, _, h, hn => absurd (len_le h.2.1 h.1) (by omega)
  | n + 1, acc, new, h, hn => by
    by_cases he : new = []
    · exact .inl he
    right
    cases hf : fresh step acc new with
    | nil => cases n <;> first | exact rfl | exact .inl rfl
    | cons y ys =>
      rw [← hf]
      refine Kept.over hs n _ _ (h.next (hs _ _ h)) ?_
      rw [List.length_append, hf, List.length_cons]; omega

omit hJ in
/-- What is left of facts less others is among them. -/
private theorem of_less (xs ys : List Fact) : ∀ f ∈ xs.filter (fun f => !decide (f ∈ ys)), f ∈ xs :=
  fun _ hf => (List.mem_filter.mp hf).1

include top in
/-- A level from the state without what it doubts on: what still stands or is new, and what that gives. -/
private theorem settled_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A)
    (gain : J.Loop "change:gain" (gainF apart)) (enough : U.length + 1 ≤ J.rounds) {lim : Nat} (small : Loops J B db U lim) {s t : Nat} (low : t < lim)
    (fewU : U.length < B) (ht : 4 ≤ t) (et : t % 2 = 1) {S S1 SL : St} {L G own T F0 F1 first D : List Fact}
    (fewL : L.length < 2 * B) (fewG : G.length < 2 * B) (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U)
    (fewF1 : F1.length < 2 ^ 57) (hF1 : ∀ f ∈ F1, f ∈ U) (fewD : D.length < B) (hD : ∀ f ∈ D, f ∈ U)
    (fewSL : SL.1.length < 8 * B ∧ SL.2.length < 4 * B) (hSL : ∀ x ∈ SL.2, x ∈ U) (hSL1 : ∀ x ∈ SL.1, x ∈ U) {rest : Form} {x : Obj}
    (r : J.R rest x (.q [.n s, .n t, stateO db S.1 S.2, popObj L, popObj G, popObj own, stateO db S1.1 S1.2, popObj T, popObj F0,
      popObj F1, popObj first, popObj D, stateO db SL.1 SL.2])) {stands new W lost gained : List Fact}
    (e1 : stands = ddS (F1.filter (fun f => !decide (f ∈ F0)) ++ (A.again SL D ++ A.draws t SL L G)))
    (e2 : new = stands.filter fun f => !decide (f ∈ A.held SL stands))
    (e3 : W = rounds (gives (fun acc => A.froms t (SL.1, SL.2 ++ acc)) fun acc => A.held (SL.1, SL.2 ++ acc)) (U.length + 1) new new)
    (e4 : lost = D.filter fun f => !decide (f ∈ W)) (e5 : gained = W.filter fun f => !decide (f ∈ D)) :
    J.R (.comp
        (Core.listF [op "dedup" (bin "concat" (.comp diffF (.pair (.sel 4) (.sel 15))) (.sel 16)), bin "concat" (.sel 5) (.sel 17),
          bin "concat" (.sel 16) (.sel 17)])
      (.comp (Core.listF (((List.range 15).map fun i => Form.sel (i + 1)) ++
          [.comp diffF (.pair (.sel 12) (.sel 15)), .comp diffF (.pair (.sel 15) (.sel 12))]))
      (.comp (Core.listF (((List.range 14).map fun i => Form.sel (i + 1)) ++ [.cond (op "null" (.sel 14)) nilF
          (.comp (.sel 1) (.comp (.prim "change:gain") (Core.listF [.sel 14, .sel 14, .sel 2, .sel 13])))]))
      (.comp (Core.listF (((List.range 13).map fun i => Form.sel (i + 1)) ++ [.comp (newF apart) (.pair (op "dedup"
          (Core.catF [.comp diffF (.pair (.sel 10) (.sel 9)), .comp (callF apart "again ") (.pair (.sel 12) (.sel 13)),
            .comp (givesF apart) (Core.listF [.sel 4, .sel 5, .sel 2, .sel 13])])) (.sel 13))])) rest)))) x
      (.q [popObj (ddS (L.filter (fun f => !decide (f ∈ W)) ++ lost)), popObj (G ++ gained), popObj (lost ++ gained)]) := by
  have inU : ∀ {xs ys : List Fact}, (∀ f ∈ xs, f ∈ U) → (∀ f ∈ ys, f ∈ xs) → ∀ f ∈ ys, f ∈ U := fun h1 h2 f hf => h1 f (h2 f hf)
  have once : ∀ {xs : List Fact}, (∀ f ∈ xs, f ∈ U) → (ddS xs).length < B := fun h1 =>
    Nat.lt_of_le_of_lt (len_le (nodup_ddS _) fun f hf => h1 f (mem_ddS.mp hf)) fewU
  have less := of_less
  have lessL : ∀ (xs ys : List Fact), (xs.filter fun f => !decide (f ∈ ys)).length ≤ xs.length := fun _ _ => List.length_filter_le _ _
  -- what still stands or is new at once
  have c1 := h.fromsO ht et SL (by omega) ⟨by omega, hSL⟩ G (by omega) hG
  have c2 := h.againstO ht et SL (by omega) ⟨by omega, hSL⟩ L (by omega) hL
  have c3 := h.again SL (by omega) ⟨by omega, hSL⟩ D (by omega) hD
  have hN : ∀ f ∈ F1.filter (fun f => !decide (f ∈ F0)) ++ (A.again SL D ++ A.draws t SL L G), f ∈ U := by
    intro f hf
    simp only [Family.draws, Family.doubts, List.mem_append] at hf
    rcases hf with hf | hf | hf | hf
    · exact hF1 f (less _ _ f hf)
    · exact c3.2.2 f hf
    · exact c1.2.2 f hf
    · exact c2.2.2 f hf
  have standsR := uniq_run hJ (L := F1.filter (fun f => !decide (f ∈ F0)) ++ (A.again SL D ++ A.draws t SL L G))
    (x := Core.catF [.comp diffF (.pair (.sel 10) (.sel 9)), .comp (callF apart "again ") (.pair (.sel 12) (.sel 13)),
      .comp (givesF apart) (Core.listF [.sel 4, .sel 5, .sel 2, .sel 13])])
    (by have := lessL F1 F0; simp only [Family.draws, Family.doubts, List.length_append]; omega) (cat3_run hJ (o := .q ([.n s, .n t, stateO db S.1 S.2, popObj L, popObj G, popObj own, stateO db S1.1 S1.2, popObj T, popObj F0, popObj F1,
        popObj first, popObj D, stateO db SL.1 SL.2]))
      (minus_run hJ (.pure hJ (f := .sel 10) rfl rfl) (.pure hJ (f := .sel 9) rfl rfl))
      (.comp hJ (.pure hJ (f := .pair (.sel 12) (.sel 13)) rfl rfl) c3.1)
      (.comp hJ (.pure hJ (f := Core.listF [.sel 4, .sel 5, .sel 2, .sel 13]) rfl rfl) (givesF_run hJ h ht (by omega) ⟨by omega, hSL⟩ (by omega) (by omega) hL hG)))
  have fewN := once hN
  have ndN := nodup_ddS (F1.filter (fun f => !decide (f ∈ F0)) ++ (A.again SL D ++ A.draws t SL L G))
  replace hN := inU hN fun f hf => mem_ddS.mp hf
  rw [← e1] at standsR fewN ndN hN
  have r := Calc.R.comp hJ r (one_more hJ 13 rfl (v := popObj (stands.filter fun f => !decide (f ∈ A.held SL stands)))
    (.comp hJ (.pair hJ standsR (.pure hJ (f := .sel 13) rfl rfl)) (newF_run hJ (h.held SL (by omega) ⟨by omega, hSL⟩) (by omega) hN)))
  have hW := inU hN (less stands (A.held SL stands))
  have ndW : (stands.filter fun f => !decide (f ∈ A.held SL stands)).Nodup := ndN.sublist List.filter_sublist
  rw [← e2] at r hW ndW
  clear standsR
  -- all that does
  have lenK : ∀ {acc new : List Fact}, Kept U acc new → acc.length < B ∧ new.length < B := fun k =>
    ⟨Nat.lt_of_le_of_lt (len_le k.2.1 k.1) fewU, Nat.lt_of_le_of_lt (len_le k.2.2.2 fun f hf => k.1 f (k.2.2.1 f hf)) fewU⟩
  have callsW : ∀ acc : List Fact, acc.length < B ∧ (∀ x ∈ acc, x ∈ U) → Calls J B apart "from " (.q [.n t, stateO db SL.1 (SL.2 ++ acc)]) U U (A.froms t (SL.1, SL.2 ++ acc)) :=
    fun acc k => h.fromsO ht et (SL.1, SL.2 ++ acc) (by show SL.1.length < _; omega) ⟨by show (SL.2 ++ acc).length < _; rw [List.length_append]; omega, fun x hx => (List.mem_append.mp hx).elim (hSL x) (k.2 x)⟩
  have heldW : ∀ acc : List Fact, acc.length < B ∧ (∀ x ∈ acc, x ∈ U) → Calls J B apart "held " (stateO db SL.1 (SL.2 ++ acc)) U U (A.held (SL.1, SL.2 ++ acc)) :=
    fun acc k => h.held (SL.1, SL.2 ++ acc) (by show SL.1.length < _; omega) ⟨by show (SL.2 ++ acc).length < _; rw [List.length_append]; omega, fun x hx => (List.mem_append.mp hx).elim (hSL x) (k.2 x)⟩
  have startW : Kept U new new := ⟨hW, ndW, fun _ h => h, ndW⟩
  have stepW : ∀ acc new, Kept U acc new → ∀ f ∈ gives (fun acc => A.froms t (SL.1, SL.2 ++ acc)) (fun acc => A.held (SL.1, SL.2 ++ acc)) acc new, f ∈ U :=
    fun acc new k f hf => (callsW acc ⟨(lenK k).1, k.1⟩ new (by have := (lenK k).2; omega) fun f hf => k.1 f (k.2.2.1 f hf)).2.2 f (mem_ddS.mp (less _ _ f hf))
  have allW := Kept.rounds stepW (U.length + 1) new new startW
  obtain ⟨m, hm, loopW⟩ := whileNew_run hJ (f := gainF apart) (a := .n t) (b := stateO db SL.1 SL.2) (I := Kept U)
    (step := gives (fun acc => A.froms t (SL.1, SL.2 ++ acc)) fun acc => A.held (SL.1, SL.2 ++ acc))
    (fun acc new k => gainF_run hJ (by omega) (by have := (lenK k).1; omega) (callsW acc ⟨(lenK k).1, k.1⟩) (heldW acc ⟨(lenK k).1, k.1⟩) fewU
      (by have := (lenK k).2; omega) (fun f hf => k.1 f (k.2.2.1 f hf))
      fun f hf ha => h.has _ _ f (mem_ddS.mpr hf) (List.mem_append_right _ ha))
    (fun acc new k => k.next (stepW acc new k))
    (fun acc new k => small acc new t SL low (lenK k).1 (lenK k).2 k.1 (fun f hf => k.1 f (k.2.2.1 f hf)) (by omega) (by omega) hSL1 hSL)
    (U.length + 1) new new (Kept.over stepW _ _ _ startW (by omega)) startW
  replace loopW := hJ.loop rfl gain (by omega) loopW
  have r := Calc.R.comp hJ r (one_more hJ 14 rfl (v := popObj (rounds (gives (fun acc => A.froms t (SL.1, SL.2 ++ acc))
      fun acc => A.held (SL.1, SL.2 ++ acc)) (U.length + 1) new new))
    (ifAny_run hJ (x := .sel 14) (L := new) rfl rfl (by rintro rfl; rfl) fun _ =>
      .comp hJ (.comp hJ (.pure hJ (f := Core.listF [.sel 14, .sel 14, .sel 2, .sel 13]) rfl rfl) loopW)
        (.pure hJ (f := .sel 1) rfl rfl)))
  have fewW := Nat.lt_of_le_of_lt (len_le allW.2 allW.1) fewU
  rw [← e3] at r fewW
  clear allW loopW startW stepW callsW heldW
  -- what is lost and gained by it
  have r := Calc.R.comp hJ r (more_run hJ 15 rfl
    (.cons hJ (minus_run hJ (L := D) (M := W) (.pure hJ (f := .sel 12) rfl rfl) (.pure hJ (f := .sel 15) rfl rfl))
      (.cons hJ (minus_run hJ (L := W) (M := D) (.pure hJ (f := .sel 15) rfl rfl) (.pure hJ (f := .sel 12) rfl rfl)) (.nil hJ))))
  have l1 := lessL D W
  have l2 := lessL W D
  have l3 := lessL L W
  rw [← e4, ← e5] at r
  rw [← e4] at l1
  rw [← e5] at l2
  refine Calc.R.comp hJ r (.cons hJ (uniq_run hJ (by rw [List.length_append]; omega) (join_run hJ
      (minus_run hJ (.pure hJ (f := .sel 4) rfl rfl) (.pure hJ (f := .sel 15) rfl rfl)) (.pure hJ (f := .sel 16) rfl rfl)))
    (.cons hJ (join_run hJ (.pure hJ (f := .sel 5) rfl rfl) (.pure hJ (f := .sel 17) rfl rfl))
      (.cons hJ (join_run hJ (.pure hJ (f := .sel 16) rfl rfl) (.pure hJ (f := .sel 17) rfl rfl)) (.nil hJ))))

include top in
/-- A level settles what Family.level says, where its definitions answer as they do there, however many facts the store
holds. -/
theorem levelF_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A)
    (doubt : J.Loop "change:doubt" (doubtF apart))
    (gain : J.Loop "change:gain" (gainF apart)) (enough : U.length + 1 ≤ J.rounds) {lim : Nat} (small : Loops J B db U lim) {s t : Nat} (low : t < lim)
    (fewU : U.length < B) (fewW : W.length < B) (hs : 4 ≤ s) (ht : 4 ≤ t) (es : s % 2 = 0) (et : t % 2 = 1) {S : St} {L G own : List Fact}
    (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) (fewL : L.length < 2 * B) (fewG : G.length < 2 * B)
    (fewO : own.length < 2 ^ 57) (hS : ∀ f ∈ S.2, f ∈ U) (hS0 : ∀ f ∈ S.1, f ∈ U) (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U) (hO : ∀ f ∈ own, f ∈ U) :
    J.R (levelF apart) (.q [.n s, .n t, stateO db S.1 S.2, popObj L, popObj G, popObj own])
      (.q [popObj (A.level (U.length + 1) s t S L G own).1, popObj (A.level (U.length + 1) s t S L G own).2.1,
        popObj (A.level (U.length + 1) s t S L G own).2.2]) := by
  have inU : ∀ {xs ys : List Fact}, (∀ f ∈ xs, f ∈ U) → (∀ f ∈ ys, f ∈ xs) → ∀ f ∈ ys, f ∈ U := fun h1 h2 f hf => h1 f (h2 f hf)
  have once : ∀ {xs : List Fact}, (∀ f ∈ xs, f ∈ U) → (ddS xs).length < B := fun h1 =>
    Nat.lt_of_le_of_lt (len_le (nodup_ddS _) fun f hf => h1 f (mem_ddS.mp hf)) fewU
  have less : ∀ (xs ys : List Fact), ∀ f ∈ xs.filter (fun f => !decide (f ∈ ys)), f ∈ xs := fun _ _ f hf => (List.mem_filter.mp hf).1
  have lessL : ∀ (xs ys : List Fact), (xs.filter fun f => !decide (f ∈ ys)).length ≤ xs.length := fun _ _ => List.length_filter_le _ _
  -- the state after
  generalize hS1 : S.after L G = S1
  have few1 : S1.1.length < 4 * B ∧ S1.2.length < 4 * B := by
    subst hS1
    have := lessL S.2 L
    simp only [St.after, gainedOf, List.length_append]; omega
  have in1 : ∀ x ∈ S1.2, x ∈ U := by
    subst hS1
    exact fun x hx => (List.mem_append.mp hx).elim (fun hx => hS x (List.mem_filter.mp hx).1) (hG x)
  have r := one_more hJ (xs := [.n s, .n t, stateO db S.1 S.2, popObj L, popObj G, popObj own]) 6 rfl
    (v := stateO db S1.1 S1.2) (f := .comp shiftF (Core.listF [.sel 3, .sel 4, .sel 5])) (by
      subst hS1
      exact .comp hJ (.pure hJ rfl rfl) (shiftF_run hJ (by simp only [List.length_append]; omega) (by omega)))
  -- the groups touched
  have c1 := h.fromsE hs es S (by omega) ⟨by omega, hS⟩ L (by omega) hL
  have c2 := h.againstE hs es S (by omega) ⟨by omega, hS⟩ G (by omega) hG
  have c3 := h.fromsE hs es S1 (by omega) ⟨by omega, in1⟩ G (by omega) hG
  have c4 := h.againstE hs es S1 (by omega) ⟨by omega, in1⟩ L (by omega) hL
  have hT : ∀ f ∈ A.doubts s S L G ++ A.draws s S1 L G, f ∈ W := by
    intro f hf
    simp only [Family.draws, Family.doubts, List.mem_append] at hf
    rcases hf with (hf | hf) | (hf | hf)
    · exact c1.2.2 f hf
    · exact c2.2.2 f hf
    · exact c3.2.2 f hf
    · exact c4.2.2 f hf
  have r := Calc.R.comp hJ r (one_more hJ 7 rfl (v := popObj (ddS (A.doubts s S L G ++ A.draws s S1 L G)))
    (uniq_run hJ (by simp only [Family.draws, Family.doubts, List.length_append]; omega) (join_run hJ
      (.comp hJ (.pure hJ (f := Core.listF [.sel 4, .sel 5, .sel 1, .sel 3]) rfl rfl) (doubtsF_run hJ h hs (by omega) ⟨by omega, hS⟩ (by omega) (by omega) hL hG))
      (.comp hJ (.pure hJ (f := Core.listF [.sel 4, .sel 5, .sel 1, .sel 7]) rfl rfl) (givesF_run hJ h hs (by omega) ⟨by omega, in1⟩ (by omega) (by omega) hL hG)))))
  have fewT := Nat.lt_of_le_of_lt (len_le (nodup_ddS _) fun f hf => hT f (mem_ddS.mp hf)) fewW
  replace hT : ∀ f ∈ ddS (A.doubts s S L G ++ A.draws s S1 L G), f ∈ W := fun f hf => hT f (mem_ddS.mp hf)
  generalize eT : ddS (A.doubts s S L G ++ A.draws s S1 L G) = T at *
  -- what they fold to before and after
  have f0 := h.fold S (by omega) ⟨by omega, hS⟩
  have f1 := h.fold S1 (by omega) ⟨by omega, in1⟩
  have r := Calc.R.comp hJ r (one_more hJ 8 rfl (v := popObj (A.fold S T)) (ifAny_run hJ (x := .sel 8) (L := T) rfl rfl
    (by rintro rfl; exact Calls.nil hJ (by omega) f0) fun _ => .comp hJ (.pure hJ (f := .pair (.sel 8) (.sel 3)) rfl rfl) (f0 T (by omega) hT).1))
  have r := Calc.R.comp hJ r (one_more hJ 9 rfl (v := popObj (A.fold S1 T)) (ifAny_run hJ (x := .sel 8) (L := T) rfl rfl
    (by rintro rfl; exact Calls.nil hJ (by omega) f1) fun _ => .comp hJ (.pure hJ (f := .pair (.sel 8) (.sel 7)) rfl rfl) (f1 T (by omega) hT).1))
  obtain ⟨-, fewF0, hF0⟩ := f0 T (by omega) hT
  obtain ⟨-, fewF1, hF1⟩ := f1 T (by omega) hT
  generalize eF0 : A.fold S T = F0 at *
  generalize eF1 : A.fold S1 T = F1 at *
  -- the first doubts
  have c1 := h.fromsO ht et S (by omega) ⟨by omega, hS⟩ L (by omega) hL
  have c2 := h.againstO ht et S (by omega) ⟨by omega, hS⟩ G (by omega) hG
  have hA : ∀ f ∈ own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G), f ∈ U := by
    intro f hf
    simp only [Family.doubts, List.mem_append] at hf
    rcases hf with hf | hf | hf | hf
    · exact hO f hf
    · exact hF0 f (less _ _ f hf)
    · exact c1.2.2 f hf
    · exact c2.2.2 f hf
  have r := Calc.R.comp hJ r (one_more hJ 10 rfl (v := popObj (ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G))))
    (uniq_run hJ (by have := lessL F0 F1; simp only [Family.doubts, List.length_append]; omega) (cat3_run hJ (.pure hJ (f := .sel 6) rfl rfl)
      (minus_run hJ (.pure hJ (f := .sel 9) rfl rfl) (.pure hJ (f := .sel 10) rfl rfl))
      (.comp hJ (.pure hJ (f := Core.listF [.sel 4, .sel 5, .sel 2, .sel 3]) rfl rfl) (doubtsF_run hJ h ht (by omega) ⟨by omega, hS⟩ (by omega) (by omega) hL hG)))))
  have fewA := once hA
  have ndA := nodup_ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G))
  replace hA := inU hA fun f hf => mem_ddS.mp hf
  generalize eA : ddS (own ++ (F0.filter (fun f => !decide (f ∈ F1)) ++ A.doubts t S L G)) = first at *
  -- all of them
  have callsD := h.fromsO ht et S (by omega) ⟨by omega, hS⟩
  have startD : Kept U first first := ⟨hA, ndA, fun _ h => h, ndA⟩
  have stepD : ∀ acc new, Kept U acc new → ∀ f ∈ (fun _ N => A.froms t S N) acc new, f ∈ U := fun acc new k =>
    (callsD new (by have := len_le k.2.2.2 (fun f hf => k.1 f (k.2.2.1 f hf)); omega) fun f hf => k.1 f (k.2.2.1 f hf)).2.2
  have allD := Kept.rounds stepD (U.length + 1) first first startD
  obtain ⟨m, hm, loopD⟩ := whileNew_run hJ (f := doubtF apart) (a := .n t) (b := stateO db S.1 S.2) (I := Kept U)
    (step := fun _ N => A.froms t S N)
    (fun acc new k => doubtF_run hJ callsD (by have := len_le k.2.2.2 (fun f hf => k.1 f (k.2.2.1 f hf)); omega)
      fun f hf => k.1 f (k.2.2.1 f hf)) (fun acc new k => k.next (stepD acc new k))
    (fun acc new k => small acc new t S low (Nat.lt_of_le_of_lt (len_le k.2.1 k.1) fewU)
      (Nat.lt_of_le_of_lt (len_le k.2.2.2 fun f hf => k.1 f (k.2.2.1 f hf)) fewU) k.1 (fun f hf => k.1 f (k.2.2.1 f hf)) (by omega) (by omega) hS0 hS)
    (U.length + 1) first first
    (Kept.over stepD _ _ _ startD (by omega)) startD
  replace loopD := hJ.loop rfl doubt (by omega) loopD
  have r := Calc.R.comp hJ r (one_more hJ 11 rfl (v := popObj (rounds (fun _ N => A.froms t S N) (U.length + 1) first first))
    (ifAny_run hJ (x := .sel 11) (L := first) rfl rfl (by rintro rfl; rfl) fun _ =>
      .comp hJ (.comp hJ (.pure hJ (f := Core.listF [.sel 11, .sel 11, .sel 2, .sel 3]) rfl rfl) loopD)
        (.pure hJ (f := .sel 1) rfl rfl)))
  have fewD := Nat.lt_of_le_of_lt (len_le allD.2 allD.1) fewU
  have ndD := allD.2
  replace hD := allD.1
  generalize eD : rounds (fun _ N => A.froms t S N) (U.length + 1) first first = D at *
  clear allD loopD startD stepD
  -- the state without them
  generalize hSL : S1.after D [] = SL
  have fewSL : SL.1.length < 8 * B ∧ SL.2.length < 4 * B := by
    subst hSL
    have := lessL S1.2 D
    simp only [St.after, gainedOf, List.length_append, List.length_nil]; omega
  have r := Calc.R.comp hJ r (one_more hJ (f := .comp shiftF (Core.listF [.sel 7, .sel 12, nilF])) 12 rfl (v := stateO db SL.1 SL.2) (by
    subst hSL
    exact .comp hJ (.pure hJ rfl rfl) (shiftF_run hJ (L := D) (G := []) (by simp only [List.length_append]; omega) (by simp only [List.length_nil]; omega))))
  have inL : ∀ x ∈ SL.2, x ∈ U := by
    subst hSL
    exact fun x hx => (List.mem_append.mp hx).elim (fun hx => in1 x (List.mem_filter.mp hx).1) fun hx => absurd hx List.not_mem_nil
  have inL1 : ∀ x ∈ SL.1, x ∈ U := by
    subst hSL hS1
    intro x hx
    simp only [St.after, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hS0 x hx
    · exact hL x hx
    · exact hD x hx
  have all := settled_run hJ top h gain enough small low fewU ht et fewL fewG hL hG fewF1 hF1 fewD hD fewSL inL inL1 r rfl rfl rfl rfl rfl
  subst hSL eD eA eF1 eF0 eT hS1
  exact all

end
end
end Core.Change
