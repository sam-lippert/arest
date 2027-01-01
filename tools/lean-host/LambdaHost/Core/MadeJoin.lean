import LambdaHost.Core.Root
import LambdaHost.Core.Made

/-! # A leg of a join, planned and made by lambda

The object of a leg is ⟨fact type, its arguments, whether it is denied, the roles whose value names one fact, ⟨the role, the
statement that reads the fact type by it⟩ for each role, the statement that reads it whole, the facts of a literal
relation⟩. An argument is ⟨var, number⟩ or ⟨val, constant⟩. The variables bound before the leg are a sequence of
⟨number, column⟩. -/
namespace Core.Made
open Mu Algebra Join JoinForm

def argO : Arg → Obj
  | .var i => .q [.a "var", .n i]
  | .val c => .q [.a "val", con (.a c)]

/-- A check with the place it is made at, counted from 1: what it compares with is a constant, a column or a field. -/
def chkO (j : Nat) : Chk → Obj
  | .val c => .q [.a "val", .n (j + 1), con (.a c)]
  | .src (.row k) => .q [.a "row", .n (j + 1), .n (k + 1)]
  | .src (.fld i) => .q [.a "fld", .n (j + 1), .n (i + 1)]
  | .fresh => .q [.a "new", .n (j + 1), .q []]

def srcO : Src → Obj
  | .row k => .q [.a "row", .n (k + 1)]
  | .fld j => .q [.a "fld", .n (j + 1)]

def chksO (j : Nat) (cs : List Chk) : List Obj := (cs.zipIdx j).map fun (c, j) => chkO j c
/-- The variables bound, each with where its value comes from. -/
def envO (B : List Nat) (S : List Src) : List Obj := (B.zip S).map fun (i, s) => .q [.n i, srcO s]

/-- What is planned so far: the variables bound, where the value of each comes from, and the checks, each with its place. -/
abbrev Planned := List Nat × List Src × List (Chk × Nat)

def plannedO (p : Planned) : Obj := .q [.q (envO p.1 p.2.1), .q (p.2.2.map fun (c, j) => chkO j c)]

/-- One argument planned, as planArgs plans each. -/
def planOne (p : Planned) (a : Arg × Nat) : Planned :=
  match a.1 with
  | .val c => (p.1, p.2.1, p.2.2 ++ [(.val c, a.2)])
  | .var i => match p.1.idxOf? i with
    | some k => (p.1, p.2.1, p.2.2 ++ [(.src (p.2.1[k]?.getD (.row 0)), a.2)])
    | none => (p.1 ++ [i], p.2.1 ++ [.fld a.2], p.2.2 ++ [(.fresh, a.2)])

theorem foldl_planOne : ∀ (as : List Arg) (B : List Nat) (S : List Src) (j : Nat) (cs : List (Chk × Nat)),
    (as.zipIdx j).foldl planOne (B, S, cs) =
      ((planArgs B S j as).2.1, (planArgs B S j as).2.2, cs ++ (planArgs B S j as).1.zipIdx j)
  | [], B, S, j, cs => by simp [planArgs]
  | .val c :: as, B, S, j, cs => by
    simp only [List.zipIdx_cons, List.foldl_cons, planOne, foldl_planOne as, planArgs, List.append_assoc, List.singleton_append]
  | .var i :: as, B, S, j, cs => by
    cases h : B.idxOf? i <;>
      simp only [List.zipIdx_cons, List.foldl_cons, planOne, h, foldl_planOne as, planArgs, List.append_assoc, List.singleton_append]

/-- Over ⟨⟨argument, place⟩, ⟨variables, checks⟩⟩: both with the argument planned. -/
def planStep : Form :=
  let arg := Form.comp (.sel 1) (.sel 1)
  let place := Form.comp (.sel 2) (.sel 1)
  let env := Form.comp (.sel 1) (.sel 2)
  let found := Form.comp (.filter (eqF (.comp (.sel 1) (.sel 1)) (.sel 2))) (.comp (.prim "distr") (.pair env (.comp (.sel 2) arg)))
  let put := fun (c : Form) => Form.comp (.prim "concat") (.pair (.comp (.sel 2) (.sel 2)) (listF [c]))
  let source := Form.comp (.sel 2) (.comp (.sel 1) (.comp (.sel 1) found))
  .cond (eqF (.comp (.sel 1) arg) (.const (.a "val")))
    (.pair env (put (listF [.const (.a "val"), place, .comp (.sel 2) arg])))
    (.cond (.comp (.prim "null") found)
      (.pair (.comp (.prim "concat") (.pair env (listF [.pair (.comp (.sel 2) arg) (.pair (.const (.a "fld")) place)])))
        (put (listF [.const (.a "new"), place, .const (.q [])])))
      (.pair env (put (listF [.comp (.sel 1) source, place, .comp (.sel 2) source]))))

theorem chkO_val (j : Nat) (c : String) : chkO j (.val c) = .q [.a "val", .n (j + 1), con (.a c)] := rfl
theorem chkO_row (j k : Nat) : chkO j (.src (.row k)) = .q [.a "row", .n (j + 1), .n (k + 1)] := rfl
theorem chkO_fld (j k : Nat) : chkO j (.src (.fld k)) = .q [.a "fld", .n (j + 1), .n (k + 1)] := rfl
theorem chkO_fresh (j : Nat) : chkO j .fresh = .q [.a "new", .n (j + 1), .q []] := rfl
theorem evF_cond_def (p f g : Form) (x : Obj) : evF (.cond p f g) x = (match evF p x with
    | some (.a "T") => evF f x
    | some (.a "F") => evF g x
    | _ => none) := rfl
theorem envO_snoc {B : List Nat} {S : List Src} (hl : B.length = S.length) (i : Nat) (s : Src) :
    envO (B ++ [i]) (S ++ [s]) = envO B S ++ [.q [.n i, srcO s]] := by
  simp [envO, List.zip_append hl]

/-- The entries of a variable among those bound: of one that is bound, the first says where its value comes from. -/
theorem env_found (i : Nat) : ∀ (B : List Nat) (S : List Src), B.length = S.length →
    match B.idxOf? i with
    | some k => ∃ more, (B.zip S).filter (·.1 == i) = (i, S[k]?.getD (.row 0)) :: more
    | none => (B.zip S).filter (·.1 == i) = []
  | [], [], _ => rfl
  | b :: B, s :: S, h => by
    have ih := env_found i B S (by simpa using h)
    by_cases e : b = i
    · subst e; simp [List.idxOf?_cons]
    · have e' : (b == i) = false := by simpa using e
      cases h' : B.idxOf? i with
      | none => rw [h'] at ih; simp [List.idxOf?_cons, e', h', ih]
      | some k => rw [h'] at ih; obtain ⟨more, ih⟩ := ih; simp [List.idxOf?_cons, e', h', ih]

theorem evF_planStep (a : Arg × Nat) (p : Planned) (hl : p.1.length = p.2.1.length) :
    evF planStep (.q [.q [argO a.1, .n (a.2 + 1)], plannedO p]) = some (plannedO (planOne p a)) ∧
      (planOne p a).1.length = (planOne p a).2.1.length := by
  obtain ⟨a, j⟩ := a
  obtain ⟨B, S, cs⟩ := p
  simp only at hl
  cases a with
  | val c =>
    refine ⟨?_, hl⟩
    simp [planStep, evF, prim, argO, plannedO, planOne, eqF, evF_listF, chkO_val, Obj.beq, tv, T, Obj.seq?]
  | var i =>
    have look : evF (.comp (.filter (eqF (.comp (.sel 1) (.sel 1)) (.sel 2))) (.comp (.prim "distr") (.pair (.comp (.sel 1) (.sel 2))
        (.comp (.sel 2) (.comp (.sel 1) (.sel 1)))))) (.q [.q [argO (.var i), .n (j + 1)], plannedO (B, S, cs)]) =
        some (.q (((B.zip S).filter (·.1 == i)).map fun e => .q [.q [.n e.1, srcO e.2], .n i])) := by
      have step : ∀ e : Nat × Src, evF (eqF (.comp (.sel 1) (.sel 1)) (.sel 2)) (.q [.q [.n e.1, srcO e.2], .n i]) = some (tv (e.1 == i)) := by
        intro e; simp [eqF, evF, prim, Obj.beq]
      have all : evF (.comp (.prim "distr") (.pair (.comp (.sel 1) (.sel 2)) (.comp (.sel 2) (.comp (.sel 1) (.sel 1)))))
          (.q [.q [argO (.var i), .n (j + 1)], plannedO (B, S, cs)]) =
          some (.q ((B.zip S).map fun e => .q [.q [.n e.1, srcO e.2], .n i])) := by
        simp [evF, prim, argO, plannedO, envO]
      rw [evF_comp, all, Option.bind_some, evF_filter _ _ (by
        intro y hy; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy; rw [step]; rfl), List.filter_map]
      congr 3
      exact List.filter_congr fun e _ => by rw [Function.comp, step, holds_tv]
    have e := env_found i B S hl
    cases h : B.idxOf? i with
    | none =>
      rw [h] at e
      rw [show (B.zip S).filter (·.1 == i) = [] from e] at look
      refine ⟨?_, by simp [planOne, h, hl]⟩
      simp only [List.map_nil, argO, plannedO] at look
      generalize hf : Form.comp (.filter _) _ = found at look
      simp only [planStep, hf]
      simp [evF_cond_def, evF_comp, evF_pair, look, planOne, h, eqF, evF_sel, evF_prim, prim, evF_const, evF_listF, argO, plannedO, envO_snoc hl,
        chkO_fresh, Obj.beq, tv, T, F, Obj.seq?, srcO]
    | some k =>
      rw [h] at e
      obtain ⟨more, e⟩ := e
      rw [e] at look
      refine ⟨?_, by simp [planOne, h, hl]⟩
      simp only [List.map_cons, argO, plannedO] at look
      generalize hf : Form.comp (.filter _) _ = found at look
      simp only [planStep, hf]
      cases hs : S[k]?.getD (.row 0) <;> rw [hs] at look <;>
        simp [evF_cond_def, evF_comp, evF_pair, look, planOne, h, hs, eqF, evF_sel, evF_prim, prim, evF_const, evF_listF, argO, plannedO,
          chkO_row, chkO_fld, Obj.beq, tv, F, Obj.seq?, srcO]

/-- Over ⟨arguments, variables bound⟩, each variable with its column: ⟨variables after, checks⟩. -/
def planF : Form :=
  .comp (foldF planStep) (.pair (.comp numberedF (.sel 1)) (.pair (.sel 2) (.const (.q []))))

/-- What planning a leg's arguments answers: planArgs, each check with its place. -/
def planO (B : List Nat) (S : List Src) (as : List Arg) : Obj :=
  plannedO ((planArgs B S 0 as).2.1, (planArgs B S 0 as).2.2, (planArgs B S 0 as).1.zipIdx)

theorem evF_planF {B : List Nat} {S : List Src} (hl : B.length = S.length) (as : List Arg) (ha : as.length < 2 ^ 62) :
    evF planF (.q [.q (as.map argO), .q (envO B S)]) = some (planO B S as) := by
  have n : numbered (as.map argO) = as.zipIdx.map fun a => .q [argO a.1, .n (a.2 + 1)] := by
    simp [numbered, List.zipIdx_map]
  have same : ∀ (pre : List (Arg × Nat)) (p : Planned), p.1.length = p.2.1.length →
      (pre.foldl planOne p).1.length = (pre.foldl planOne p).2.1.length := by
    intro pre
    induction pre with
    | nil => intro p h; exact h
    | cons a pre ih => intro p h; exact ih _ (evF_planStep a p h).2
  have f := evF_foldF (step := planStep) (ea := fun a : Arg × Nat => .q [argO a.1, .n (a.2 + 1)]) (es := plannedO) (st := planOne)
    as.zipIdx (B, S, []) fun pre a _ _ => (evF_planStep a _ (same pre _ hl)).1
  rw [foldl_planOne, List.nil_append] at f
  have z : evF (.pair (.comp numberedF (.sel 1)) (.pair (.sel 2) (.const (.q [])))) (.q [.q (as.map argO), .q (envO B S)]) =
      some (.q [.q (as.zipIdx.map fun a => .q [argO a.1, .n (a.2 + 1)]), plannedO (B, S, [])]) := by
    have := evF_numberedF (as.map argO) (by simpa using ha)
    rw [n] at this
    simp [evF_pair, evF_comp, evF_sel, this, evF_const, plannedO]
  rw [planF, evF_comp, z, Option.bind_some, f, planO]

/-! ## The functions that a leg's checks make

Each is over the checks, in the order of their places. -/

/-- The function that answers a field of the fact, over its place. -/
def bField (j : Form) : Form := bComp j (.const (.n 2))
def bCol (k : Form) : Form := bComp k (.const (.n 1))
def bEq (a b : Form) : Form := bComp (.const (.a "eq")) (bPair a b)
def isF (kind : String) : Form := eqF (.sel 1) (.const (.a kind))

/-- Over a check: the test of ⟨row, fact⟩ that it is. -/
def bCheck : Form :=
  .cond (isF "val") (bEq (bField (.sel 2)) (.sel 3))
    (.cond (isF "row") (bEq (bCol (.sel 3)) (bField (.sel 2)))
      (.cond (isF "fld") (bEq (bField (.sel 3)) (bField (.sel 2))) (.const (con T))))

/-- Over a check: the same, where one that reads the row is none. -/
def bFactCheck : Form := .cond (isF "row") (.const (con T)) bCheck

theorem evF_bCheck (j : Nat) (c : Chk) : evF bCheck (chkO j c) = some (chkF j c).lam := by
  rcases c with c | (k | i) | _ <;> rfl
theorem evF_bFactCheck (j : Nat) (c : Chk) : evF bFactCheck (chkO j c) = some (chkF j (dropRow c)).lam := by
  rcases c with c | (k | i) | _ <;> rfl

/-- Over ⟨tests⟩: that all of them hold. -/
def bAll : Form :=
  .comp (.insert (bComp (.const (.a "and")) (bPair (.sel 1) (.sel 2))))
    (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [con T]))))

/-- Over the checks: that a fact has as many values as there are checks, and that the checks hold, each as one makes it. -/
def bTest (one : Form) : Form :=
  bCond (bEq (.const (Form.comp (.prim "length") (.sel 2)).lam) (bConst (.prim "length"))) (.comp bAll (.alpha one)) (.const (con F))

theorem evF_bAll {d : Chk → Chk} : ∀ (cs : List Chk) (j : Nat),
    evF bAll (.q ((cs.zipIdx j).map fun (c, j) => (chkF j (d c)).lam)) = some (chksF j (cs.map d)).lam := by
  have run : ∀ (cs : List Chk) (j : Nat), insO (evF (bComp (.const (.a "and")) (bPair (.sel 1) (.sel 2))))
      ((cs.zipIdx j).map (fun (c, j) => (chkF j (d c)).lam) ++ [con T]) = some (chksF j (cs.map d)).lam := by
    intro cs
    induction cs with
    | nil => intro j; rfl
    | cons c cs ih =>
      intro j
      rw [List.zipIdx_cons, List.map_cons, List.cons_append, insO_end, ih (j + 1), Option.bind_some]
      exact ev_comp rfl (ev_pair rfl rfl)
  intro cs j
  rw [bAll, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  exact run cs j

theorem evF_bTest {one : Form} {d : Chk → Chk} (h : ∀ j c, evF one (chkO j c) = some (chkF j (d c)).lam) (cs : List Chk) :
    evF (bTest one) (.q (chksO 0 cs)) = some (JoinForm.testF cs.length (cs.map d)).lam := by
  have len : evF (.prim "length") (.q (chksO 0 cs)) = some (.n cs.length) := by simp [evF_prim, prim, chksO]
  have each : evF (.comp bAll (.alpha one)) (.q (chksO 0 cs)) = some (chksF 0 (cs.map d)).lam := by
    rw [evF_comp, chksO, evF_each (g := fun (c, j) => (chkF j (d c)).lam) _ fun a _ => h a.2 a.1]
    exact evF_bAll cs 0
  exact ev_cond (ev_comp rfl (ev_pair rfl (ev_const len))) each rfl

/-- The checks that compare the fact with the row. -/
def rowChecks : Form := .filter (isF "row")
def bRowKey : Form := bList (.comp (.alpha (.sel 3)) rowChecks)
def bFactKey : Form := bList (.comp (.alpha (.sel 2)) rowChecks)
def noRow : Form := .comp (.prim "null") rowChecks

theorem evF_rowChecks : ∀ (cs : List Chk) (j : Nat), evF rowChecks (.q (chksO j cs)) =
    some (.q ((keyIdx j cs).map fun p => .q [.a "row", .n (p.1 + 1), .n (p.2 + 1)])) := by
  have one : ∀ j c, evF (isF "row") (chkO j c) = some (tv (match c with | .src (.row _) => true | _ => false)) := by
    intro j c; rcases c with c | (k | i) | _ <;> rfl
  intro cs j
  rw [rowChecks, evF_filter _ _ (by
    intro y hy; obtain ⟨⟨c, j⟩, _, rfl⟩ := List.mem_map.mp hy; rw [one]; rfl)]
  congr 2
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    have := ih (j + 1)
    simp only [chksO, List.zipIdx_cons, List.map_cons, List.filter_cons, one, holds_tv] at this ⊢
    rcases c with c | (k | i) | _ <;> simp [keyIdx, this, chkO_row]

theorem evF_bRowKey (cs : List Chk) : evF bRowKey (.q (chksO 0 cs)) = some (rowKeyF cs).lam := by
  rw [rowKeyF, lam_listF]
  refine ev_list ?_
  rw [evF_comp, evF_rowChecks, Option.bind_some, List.map_map]
  exact evF_each _ fun _ _ => rfl
theorem evF_bFactKey (cs : List Chk) : evF bFactKey (.q (chksO 0 cs)) = some (factKeyF cs).lam := by
  rw [factKeyF, lam_listF]
  refine ev_list ?_
  rw [evF_comp, evF_rowChecks, Option.bind_some, List.map_map]
  exact evF_each _ fun _ _ => rfl
theorem evF_noRow (cs : List Chk) : evF noRow (.q (chksO 0 cs)) = some (tv (keyIdx 0 cs).isEmpty) := by
  rw [noRow, evF_comp, evF_rowChecks, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]

/-! ## The function of a leg

cs answers the leg's checks, and n how many arguments it has. -/

section
variable {X : Obj} {l : List Chk} {cs : Form}

def bFactOk (cs : Form) : Form := bComp (.comp (bTest bFactCheck) cs) (.const (Form.pair (.const (.q [])) (.prim "id")).lam)
theorem mk_factOk (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bFactOk cs) (factOkF l.length l) :=
  .comp (.of h (evF_bTest evF_bFactCheck l)) .lit (.inr (by simp [JoinForm.testF]))
theorem mk_rowKey (h : evF cs X = some (.q (chksO 0 l))) : Makes X (.comp bRowKey cs) (rowKeyF l) := .of h (evF_bRowKey l)
theorem mk_factKey (h : evF cs X = some (.q (chksO 0 l))) : Makes X (.comp bFactKey cs) (factKeyF l) := .of h (evF_bFactKey l)

/-- One of two, by whether the leg compares the fact with no column of the row. -/
theorem mk_keyed {a b f g : Form} (h : evF cs X = some (.q (chksO 0 l))) (hf : Makes X a f) (hg : Makes X b g) :
    Makes X (.cond (.comp noRow cs) a b) (match keyIdx 0 l with | [] => f | _ :: _ => g) := by
  have := Makes.when (c := .comp noRow cs) (q := (keyIdx 0 l).isEmpty) (by rw [evF_comp, h, Option.bind_some, evF_noRow])
    (fun _ => hf) (fun _ => hg)
  cases k : keyIdx 0 l <;> rw [k] at this <;> exact this

def bKeyed (cs : Form) : Form :=
  .cond (.comp noRow cs) (.const (Form.sel 2).lam) (bComp (.const (Form.alpha (.sel 1)).lam) (bComp
    (bFilter (bComp (.const (Form.prim "member").lam) (bPair (bComp (.comp bFactKey cs) (.const (Form.sel 1).lam)) (.const (Form.sel 2).lam))))
    (bComp (.const (Form.prim "distr").lam) (bPair (.const (Form.sel 2).lam) (bComp (bAlpha (.comp bRowKey cs)) (.const (Form.sel 1).lam))))))
theorem mk_keyedF (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bKeyed cs) (keyedF l (.sel 2)) :=
  mk_keyed h .lit (.comp .lit (.comp (.filter (.comp .lit (.pair (.comp (mk_factKey h) .lit) .lit)))
    (.comp .lit (.pair .lit (.comp (.alpha (mk_rowKey h)) .lit)))))

def bFactIndex (cs : Form) : Form :=
  bComp (.const (Form.prim "theta:keyed").lam) (bPair (.const (Form.const (.n 1)).lam)
    (bComp (bAlpha (bPair (.comp bFactKey cs) (.const (Form.prim "id").lam))) (.const (Form.sel 2).lam)))
theorem mk_factIndex (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bFactIndex cs) (factIndexF l) :=
  .comp .lit (.pair .lit (.comp (.alpha (.pair (mk_factKey h) .lit)) .lit))

def bPairsKeyed (cs : Form) : Form :=
  bComp (.const (Form.prim "concat").lam) (bComp (bAlpha (bComp (.const (Form.prim "distl").lam) (bPair (.const (Form.sel 1).lam)
      (bComp (.const (Form.alpha (.sel 2)).lam) (bComp (.const (Form.prim "theta:at_key").lam)
        (bPair (bComp (.comp bRowKey cs) (.const (Form.sel 1).lam)) (.const (Form.sel 2).lam)))))))
    (bComp (.const (Form.prim "distr").lam) (bPair (.const (Form.sel 1).lam) (bFactIndex cs))))
theorem mk_pairsKeyed (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bPairsKeyed cs) (pairsKeyedF l) :=
  .comp .lit (.comp (.alpha (.comp .lit (.pair .lit (.comp .lit (.comp .lit (.pair (.comp (mk_rowKey h) .lit) .lit))))))
    (.comp .lit (.pair .lit (mk_factIndex h))))

def bPairs (a b : Form) : Form :=
  bComp (.const (Form.prim "concat").lam) (bComp (.const (Form.alpha (.prim "distl")).lam) (bComp (.const (Form.prim "distr").lam) (bPair a b)))
theorem mk_pairs {a b f g : Form} (ha : Makes X a f) (hb : Makes X b g) : Makes X (bPairs a b) (pairs2F f g) :=
  .comp .lit (.comp .lit (.comp .lit (.pair ha hb)))

def bLegPairs (cs : Form) : Form :=
  .cond (.comp noRow cs) (.const (pairs2F (.sel 1) (.sel 2)).lam)
    (bCond (.const byKeyF.lam) (bPairsKeyed cs) (bPairs (.const (Form.sel 1).lam) (bKeyed cs)))
theorem mk_legPairs (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bLegPairs cs) (legPairsF l) :=
  mk_keyed h .lit (.cond .lit (mk_pairsKeyed h) (mk_pairs .lit (mk_keyedF h)))

/-- rd makes the function that reads the facts. -/
def bLegOn (cs rd : Form) : Form :=
  bPair (.const (Form.sel 1).lam) (bComp (bFilter (bFactOk cs)) (bComp rd (.const (Form.sel 2).lam)))
theorem mk_legOn {rd : Form} {ft : String} {r : String → Form} (h : evF cs X = some (.q (chksO 0 l))) (hr : Makes X rd (r ft)) :
    Makes X (bLegOn cs rd) (legOnF ft l.length l r) :=
  .pair .lit (.comp (.filter (mk_factOk h)) (.comp hr .lit))

def bKeepTest (said : Bool) (b : Form) : Form := if said then b else bComp (.const (Form.prim "not").lam) b
theorem mk_keepTest (said : Bool) {b f : Form} (h : Makes X b f) : Makes X (bKeepTest said b) (keepTest said f) := by
  cases said
  · exact .comp .lit h
  · exact h

def bKeepMember (said : Bool) (cs : Form) : Form :=
  bComp (.const (Form.alpha (.sel 1)).lam) (bComp (bFilter (bKeepTest said (bComp (.const (Form.prim "member").lam)
      (bPair (bComp (.comp bRowKey cs) (.const (Form.sel 1).lam)) (.const (Form.sel 2).lam)))))
    (bComp (.const (Form.prim "distr").lam) (bPair (.const (Form.sel 1).lam) (bComp (bAlpha (.comp bFactKey cs)) (.const (Form.sel 2).lam)))))
theorem mk_keepMember (said : Bool) (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bKeepMember said cs) (keepMemberF said l) :=
  .comp .lit (.comp (.filter (mk_keepTest said (.comp .lit (.pair (.comp (mk_rowKey h) .lit) .lit))))
    (.comp .lit (.pair .lit (.comp (.alpha (mk_factKey h)) .lit))))

def bKeepKeyed (said : Bool) (cs : Form) : Form :=
  bComp (.const (Form.alpha (.sel 1)).lam) (bComp (bFilter (bKeepTest said (bComp (.const (Form.prim "theta:has_key").lam)
      (bPair (bComp (.comp bRowKey cs) (.const (Form.sel 1).lam)) (.const (Form.sel 2).lam)))))
    (bComp (.const (Form.prim "distr").lam) (bPair (.const (Form.sel 1).lam) (bFactIndex cs))))
theorem mk_keepKeyed (said : Bool) (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bKeepKeyed said cs) (keepKeyedF said l) :=
  .comp .lit (.comp (.filter (mk_keepTest said (.comp .lit (.pair (.comp (mk_rowKey h) .lit) .lit))))
    (.comp .lit (.pair .lit (mk_factIndex h))))

def bKeep (said : Bool) (cs : Form) : Form :=
  .cond (.comp noRow cs) (bKeepMember said cs) (bCond (.const byKeyF.lam) (bKeepKeyed said cs) (bKeepMember said cs))
theorem mk_keep (said : Bool) (h : evF cs X = some (.q (chksO 0 l))) : Makes X (bKeep said cs) (keepF said l) :=
  mk_keyed h (mk_keepMember said h) (.cond .lit (mk_keepKeyed said h) (mk_keepMember said h))

/-- Over a source: the function that answers it of ⟨row, fact⟩. -/
def bSrc : Form := .cond (isF "row") (bCol (.sel 2)) (bField (.sel 2))
theorem mk_src (s : Src) : Makes (srcO s) bSrc (srcF s) := by cases s <;> rfl
/-- Over sources: the row that they answer. -/
def bProj : Form := bList (.alpha bSrc)
theorem mk_proj (S : List Src) : Makes (.q (S.map srcO)) bProj (projF S) := by
  rw [Makes, projF, lam_listF, List.map_map]
  exact ev_list (evF_each S fun s _ => mk_src s)

def bLegPos (cs S rd : Form) : Form :=
  bComp (bAlpha (.comp bProj S)) (bComp (bFilter (.comp (bTest bCheck) cs)) (bComp (bLegPairs cs) (bLegOn cs rd)))
theorem mk_legPos {rd S : Form} {ft : String} {r : String → Form} {ss : List Src} (h : evF cs X = some (.q (chksO 0 l)))
    (hS : evF S X = some (.q (ss.map srcO))) (hr : Makes X rd (r ft)) :
    Makes X (bLegPos cs S rd) (legPosF ft l.length l ss r) :=
  .comp (.alpha (.of hS (mk_proj ss))) (.comp (.filter (.of h (by
    have := evF_bTest (d := id) (fun j c => evF_bCheck j c) l
    rwa [List.map_id] at this))) (.comp (mk_legPairs h) (mk_legOn h hr)
      (.inr (by unfold legPairsF; split <;> simp [pairs2F]))))

def bLegKeep (said : Bool) (cs rd : Form) : Form := bComp (bKeep said cs) (bLegOn cs rd)
theorem mk_legNeg {rd : Form} {ft : String} {r : String → Form} (h : evF cs X = some (.q (chksO 0 l))) (hr : Makes X rd (r ft)) :
    Makes X (bLegKeep false cs rd) (legNegF ft l.length l r) :=
  .comp (mk_keep false h) (mk_legOn h hr) (.inr (by unfold keepF; split <;> simp [keepMemberF]))
theorem mk_legSemi {rd : Form} {ft : String} {r : String → Form} (h : evF cs X = some (.q (chksO 0 l))) (hr : Makes X rd (r ft)) :
    Makes X (bLegKeep true cs rd) (legSemiF ft l.length l r) :=
  .comp (mk_keep true h) (mk_legOn h hr) (.inr (by unfold keepF; split <;> simp [keepMemberF]))

end

/-! ## A leg, as an object

The fact type that it reads, its arguments, whether it is denied, and after these what else is known of it. The function of a leg is made of the leg, of what its arguments plan, and of nothing else. -/

def legO (l : Leg) (known : List Obj := []) : Obj :=
  .q (.a l.ft :: .q (l.args.map argO) :: tv l.neg :: known)
def varsO (B : List Nat) : List Obj := B.map .n

/-- Over variables: each with its column in the row, the first in the first. -/
def rowEnvF : Form := .comp (.alpha (.pair (.sel 1) (.pair (.const (.a "row")) (.sel 2)))) numberedF

theorem evF_rowEnvF (B : List Nat) (hB : B.length < 2 ^ 62) : evF rowEnvF (.q (varsO B)) = some (.q (envO B (rowSrcs B.length))) := by
  have e : envO B (rowSrcs B.length) = (numbered (varsO B)).map fun
      | .q [v, k] => .q [v, .q [.a "row", k]]
      | _ => .q [] := by
    apply List.ext_getElem
    · simp [envO, rowSrcs, numbered, varsO]
    · intro i h _
      simp [envO, rowSrcs, numbered, varsO, srcO]
  rw [rowEnvF, evF_comp, evF_numberedF _ (by simpa [varsO] using hB), Option.bind_some, e, numbered, List.map_map]
  exact evF_each _ fun a _ => by simp [evF_pair, evF_sel, evF_const]

/-- Over ⟨leg, variables bound⟩: what its arguments plan. -/
def planOf : Form := .comp planF (.pair (.comp (.sel 2) (.sel 1)) (.comp rowEnvF (.sel 2)))

theorem evF_planOf (l : Leg) (known : List Obj) (B : List Nat) (hB : B.length < 2 ^ 62) (hl : l.args.length < 2 ^ 62) :
    evF planOf (.q [legO l known, .q (varsO B)]) = some (planO B (rowSrcs B.length) l.args) := by
  have p : evF (.pair (.comp (.sel 2) (.sel 1)) (.comp rowEnvF (.sel 2))) (.q [legO l known, .q (varsO B)]) =
      some (.q [.q (l.args.map argO), .q (envO B (rowSrcs B.length))]) := by
    simp [evF_pair, evF_comp, evF_sel, legO, evF_rowEnvF B hB]
  rw [planOf, evF_comp, p, Option.bind_some, evF_planF (by simp [rowSrcs]) _ hl]

theorem planArgs_same : ∀ (B : List Nat) (S : List Src) (j : Nat) (as : List Arg), B.length = S.length →
    (planArgs B S j as).2.1.length = (planArgs B S j as).2.2.length
  | _, _, _, [], h => h
  | B, S, j, .val c :: as, h => planArgs_same B S (j + 1) as h
  | B, S, j, .var i :: as, h => by
    cases e : B.idxOf? i <;> simp only [planArgs, e]
    · exact planArgs_same _ _ _ as (by simp [h])
    · exact planArgs_same _ _ _ as h

theorem val_ne (c : String) : (Chk.val c != .fresh) = true := bne_iff_ne.mpr (by simp)
theorem src_ne (s : Src) : (Chk.src s != .fresh) = true := bne_iff_ne.mpr (by simp)

theorem isF_new (j : Nat) (c : Chk) : evF (isF "new") (chkO j c) = some (tv (!(c != .fresh))) := by
  rcases c with c | (k | i) | _ <;> rfl

theorem none_new : ∀ (cs : List Chk) (j : Nat),
    ((chksO j cs).filter fun y => holds (evF (isF "new") y)).isEmpty = cs.all (· != .fresh)
  | [], _ => rfl
  | c :: cs, j => by
    have ih := none_new cs (j + 1)
    simp only [chksO, List.zipIdx_cons, List.map_cons, List.filter_cons, isF_new, holds_tv, List.all_cons] at ih ⊢
    cases c != Chk.fresh
    · rfl
    · simpa using ih

theorem planArgs_fresh : ∀ (B : List Nat) (S : List Src) (j : Nat) (as : List Arg),
    (planArgs B S j as).1.all (· != .fresh) = boundIn B as
  | _, _, _, [] => rfl
  | B, S, j, .val c :: as => by
    have := planArgs_fresh B S (j + 1) as
    simpa [planArgs, boundIn, val_ne] using this
  | B, S, j, .var i :: as => by
    cases e : B.idxOf? i with
    | none =>
      have : i ∉ B := JoinForm.idxOf?_none e
      simp [planArgs, e, boundIn, this]
    | some k =>
      have m : i ∈ B := List.mem_of_getElem? (JoinForm.idxOf?_get e)
      have := planArgs_fresh B S (j + 1) as
      simpa [planArgs, e, boundIn, m, src_ne] using this

/-- Over ⟨leg, its plan, …⟩: its function. -/
def legChecks : Form := .comp (.sel 2) (.sel 2)
def legSrcs : Form := .comp (.alpha (.sel 2)) (.comp (.sel 1) (.sel 2))
/-- What reads a leg's facts of a population (rowsF). -/
def legReads : Form := bComp (.const (Form.alpha (.prim "tl")).lam)
  (bFilter (bComp (.const (Form.prim "eq").lam) (bPair (.const (Form.sel 1).lam) (bConst (.comp (.sel 1) (.sel 1))))))
def legNeg : Form := .comp (.sel 3) (.sel 1)
def legBound : Form := .comp (.prim "null") (.comp (.filter (isF "new")) legChecks)
def bLeg : Form :=
  bPair (.cond legNeg (bLegKeep false legChecks legReads) (.cond legBound (bLegKeep true legChecks legReads)
    (bLegPos legChecks legSrcs legReads))) (.const (Form.sel 2).lam)

theorem mk_leg (l : Leg) (known : List Obj) (B : List Nat) (more : List Obj) :
    Makes (.q (legO l known :: planO B (rowSrcs B.length) l.args :: more)) bLeg (legForm B l) := by
  have len : l.args.length = (planLeg B l).1.length := (JoinForm.planArgs_len _ _ _ _).symm
  have cs : evF legChecks (.q (legO l known :: planO B (rowSrcs B.length) l.args :: more)) = some (.q (chksO 0 (planLeg B l).1)) := rfl
  have ss : evF legSrcs (.q (legO l known :: planO B (rowSrcs B.length) l.args :: more)) = some (.q ((planLeg B l).2.2.map srcO)) := by
    have same := planArgs_same B (rowSrcs B.length) 0 l.args (by simp [rowSrcs])
    have : (planLeg B l).2.2.map srcO = ((planLeg B l).2.1.zip (planLeg B l).2.2).map fun p => srcO p.2 := by
      have z := List.map_snd_zip (l₁ := (planLeg B l).2.1) (l₂ := (planLeg B l).2.2) (by rw [planLeg, same]; exact Nat.le_refl _)
      conv => lhs; rw [← z, List.map_map]
      rfl
    rw [this, legSrcs, evF_comp]
    exact evF_each (e := fun p : Nat × Src => .q [.n p.1, srcO p.2]) _ fun _ _ => rfl
  have rs : Makes (.q (legO l known :: planO B (rowSrcs B.length) l.args :: more)) legReads (rowsF l.ft) :=
    .comp .lit (.filter (.comp .lit (.pair .lit (.const rfl)) (.inr (by simp))))
  have bound : evF legBound (.q (legO l known :: planO B (rowSrcs B.length) l.args :: more)) = some (tv (boundIn B l.args)) := by
    rw [legBound, evF_comp, evF_comp, cs, Option.bind_some]
    rw [evF_filter _ _ (by intro y hy; obtain ⟨⟨c, j⟩, _, rfl⟩ := List.mem_map.mp hy; rw [isF_new]; rfl), Option.bind_some, evF_prim,
      prim_null, none_new, ← planArgs_fresh B (rowSrcs B.length) 0]
    rfl
  unfold legForm
  rw [len]
  refine .pair ?_ .lit
  have := Makes.when (c := legNeg) (q := l.neg) rfl (fun _ => mk_legNeg (r := rowsF) cs rs)
    (fun _ => Makes.when bound (fun _ => mk_legSemi (r := rowsF) cs rs) (fun _ => mk_legPos (r := rowsF) cs ss rs))
  exact this

/-! ## The legs of a path, one after another

Each leg's function is made of the leg and the variables bound before it: what is said here holds of whatever function a
leg is given, what B l, which one makes of ⟨leg, its plan, the variables bound, what is made so far⟩. -/

/-- What is made so far: the variables bound, and the functions of the legs. -/
abbrev Chain := List Nat × List Form
def chainO (c : Chain) : Obj := .q [.q (varsO c.1), .q (c.2.map Form.lam)]

section
variable (what : List Nat → Leg → Form)

def chainOne (c : Chain) (l : Leg) : Chain := (nextB c.1 l, c.2 ++ [what c.1 l])
def legForms : List Nat → List Leg → List Form
  | _, [] => []
  | B, l :: ls => what B l :: legForms (nextB B l) ls

theorem foldl_chain : ∀ (ls : List Leg) (B : List Nat) (fs : List Form),
    ls.foldl (chainOne what) (B, fs) = (legsB B ls, fs ++ legForms what B ls)
  | [], _, _ => by simp [legsB, legForms]
  | l :: ls, B, fs => by rw [List.foldl_cons, chainOne, foldl_chain ls]; simp [legsB, legForms]
end

theorem planArgs_grow : ∀ (B : List Nat) (S : List Src) (j : Nat) (as : List Arg),
    (planArgs B S j as).2.1.length ≤ B.length + as.length
  | _, _, _, [] => Nat.le_refl _
  | B, S, j, .val c :: as => by
    have := planArgs_grow B S (j + 1) as
    simp only [planArgs, List.length_cons]; omega
  | B, S, j, .var i :: as => by
    cases e : B.idxOf? i <;> simp only [planArgs, e, List.length_cons]
    · have := planArgs_grow (B ++ [i]) (S ++ [.fld j]) (j + 1) as
      simp only [List.length_append, List.length_singleton] at this; omega
    · have := planArgs_grow B S (j + 1) as; omega

theorem nextB_grow (B : List Nat) (l : Leg) : (nextB B l).length ≤ B.length + l.args.length := by
  unfold nextB
  split
  · omega
  · exact planArgs_grow _ _ _ _

theorem legsB_grow : ∀ (ls : List Leg) (B : List Nat), (legsB B ls).length ≤ B.length + (ls.flatMap (·.args)).length
  | [], _ => Nat.le_refl _
  | l :: ls, B => by
    have a := legsB_grow ls (nextB B l)
    have b := nextB_grow B l
    simp only [legsB, List.flatMap_cons, List.length_append]; omega

def nextVars : Form := .cond legNeg (.sel 3) (.comp (.alpha (.sel 1)) (.comp (.sel 1) (.sel 2)))
theorem evF_nextVars (l : Leg) (known : List Obj) (B : List Nat) (more : List Obj) :
    evF nextVars (.q (legO l known :: planO B (rowSrcs B.length) l.args :: .q (varsO B) :: more)) = some (.q (varsO (nextB B l))) := by
  have n : evF legNeg (.q (legO l known :: planO B (rowSrcs B.length) l.args :: .q (varsO B) :: more)) = some (tv l.neg) := rfl
  unfold nextB
  cases e : l.neg <;> rw [e] at n
  · rw [nextVars, evF_cond_F _ _ _ _ n]
    have same := planArgs_same B (rowSrcs B.length) 0 l.args (by simp [rowSrcs])
    have z := List.map_fst_zip (l₁ := (planLeg B l).2.1) (l₂ := (planLeg B l).2.2) (by rw [planLeg, same]; exact Nat.le_refl _)
    have : varsO (planLeg B l).2.1 = ((planLeg B l).2.1.zip (planLeg B l).2.2).map fun p => .n p.1 := by
      conv => lhs; rw [← z, varsO, List.map_map]
      rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [this, evF_comp]
    exact evF_each (e := fun p : Nat × Src => .q [.n p.1, srcO p.2]) _ fun _ _ => rfl
  · rw [nextVars, evF_cond_T _ _ _ _ n]; rfl

/-- Over ⟨leg, what is made so far⟩: what is made with that leg. -/
def chainStep (one : Form) : Form :=
  .comp (.pair nextVars (.comp (.prim "concat") (.pair (.sel 4) (listF [one]))))
    (listF [.sel 1, .comp planOf (.pair (.sel 1) (.comp (.sel 1) (.sel 2))), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)])

/-- Over ⟨legs, variables bound⟩: the variables bound after them all, and the function of each. -/
def chainF (one : Form) : Form := .comp (foldF (chainStep one)) (.pair (.sel 1) (.pair (.sel 2) (.const (.q []))))

section
variable {what : List Nat → Leg → Form} {one : Form} {known : Leg → List Obj}
variable (mk : ∀ l B fs, B.length < 2 ^ 62 → Makes (.q (legO l (known l) :: planO B (rowSrcs B.length) l.args :: [.q (varsO B), .q fs])) one (what B l))
include mk

theorem evF_chainStep (l : Leg) (c : Chain) (hB : c.1.length < 2 ^ 62) (hl : l.args.length < 2 ^ 62) :
    evF (chainStep one) (.q [legO l (known l), chainO c]) = some (chainO (chainOne what c l)) := by
  obtain ⟨B, fs⟩ := c
  have bind : evF (listF [.sel 1, .comp planOf (.pair (.sel 1) (.comp (.sel 1) (.sel 2))), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)])
      (.q [legO l (known l), chainO (B, fs)]) = some (.q (legO l (known l) :: planO B (rowSrcs B.length) l.args :: [.q (varsO B), .q (fs.map Form.lam)])) := by
    have := evF_planOf l (known l) B hB hl
    simp [evF_listF, evF_sel, evF_comp, evF_pair, chainO, this]
  have vars := evF_nextVars l (known l) B [.q (fs.map Form.lam)]
  have leg := mk l B (fs.map Form.lam) hB
  rw [Makes] at leg
  rw [chainStep, evF_comp, bind, Option.bind_some, evF_pair, vars, evF_comp, evF_pair, evF_listF]
  simp [leg, evF_sel, evF_prim, prim_concat2, chainO, chainOne]

theorem evF_chainF (ls : List Leg) (B : List Nat) (h : B.length + (ls.flatMap (·.args)).length < 2 ^ 62) :
    evF (chainF one) (.q [.q (ls.map fun l => legO l (known l)), .q (varsO B)]) = some (chainO (legsB B ls, legForms what B ls)) := by
  have f := evF_foldF (step := chainStep one) (ea := fun l => legO l (known l)) (es := chainO) (st := chainOne what) ls (B, []) fun pre a post e => by
    rw [foldl_chain]
    have g := legsB_grow pre B
    rw [e, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at h
    exact evF_chainStep mk a _ (by simp only; omega) (by omega)
  rw [foldl_chain, List.nil_append] at f
  exact f
end

/-- Over the functions of legs: the first asked first, and each of what the one before it answers. -/
def bChain : Form :=
  .comp (.insert (bComp (.sel 2) (.sel 1))) (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [(Form.prim "id").lam]))))

theorem legsF_plain (ls : List Leg) (B : List Nat) : legsF B ls ≠ .prim "apndl" := by
  cases ls <;> simp [legsF]

theorem mk_legs (ls : List Leg) (B : List Nat) : Makes (.q ((legForms (fun B l => legForm B l) B ls).map Form.lam)) bChain (legsF B ls) := by
  have run : ∀ (ls : List Leg) (B : List Nat), insO (evF (bComp (.sel 2) (.sel 1))) ((legForms (fun B l => legForm B l) B ls).map Form.lam ++ [(Form.prim "id").lam]) =
      some (legsF B ls).lam := by
    intro ls
    induction ls with
    | nil => intro B; rfl
    | cons l ls ih =>
      intro B
      rw [legForms, List.map_cons, List.cons_append, insO_end, ih (nextB B l), Option.bind_some, legsF, lam_comp _ _ (.inr (legsF_plain _ _))]
      exact ev_comp rfl rfl
  rw [Makes, bChain, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  exact run ls B

/-! ## What a rule concludes, and what it compares -/

def found? : Option Form → Obj
  | some f => .q [f.lam]
  | none => .q []

/-- Over ⟨argument, variables with their columns⟩: the function that reads it of a row, in a sequence, which is empty
where the argument is a variable that no leg binds. -/
def readOut : Form :=
  let found := Form.comp (.filter (eqF (.comp (.sel 1) (.sel 1)) (.sel 2))) (.comp (.prim "distr") (.pair (.sel 2) (.comp (.sel 2) (.sel 1))))
  .cond (eqF (.comp (.sel 1) (.sel 1)) (.const (.a "val"))) (listF [.comp (.sel 2) (.sel 1)])
    (.cond (.comp (.prim "null") found) (.const (.q [])) (listF [.comp (.sel 2) (.comp (.sel 2) (.comp (.sel 1) (.comp (.sel 1) found)))]))

theorem evF_readOut (B : List Nat) (a : Arg) : evF readOut (.q [argO a, .q (envO B (rowSrcs B.length))]) = some (found? (outF B a)) := by
  cases a with
  | val c => rfl
  | var i =>
    have step : ∀ e : Nat × Src, evF (eqF (.comp (.sel 1) (.sel 1)) (.sel 2)) (.q [.q [.n e.1, srcO e.2], .n i]) = some (tv (e.1 == i)) := by
      intro e; simp [eqF, evF, prim, Obj.beq]
    have look : evF (.comp (.filter (eqF (.comp (.sel 1) (.sel 1)) (.sel 2))) (.comp (.prim "distr") (.pair (.sel 2) (.comp (.sel 2) (.sel 1)))))
        (.q [argO (.var i), .q (envO B (rowSrcs B.length))]) =
        some (.q (((B.zip (rowSrcs B.length)).filter (·.1 == i)).map fun e => .q [.q [.n e.1, srcO e.2], .n i])) := by
      have all : evF (.comp (.prim "distr") (.pair (.sel 2) (.comp (.sel 2) (.sel 1)))) (.q [argO (.var i), .q (envO B (rowSrcs B.length))]) =
          some (.q ((B.zip (rowSrcs B.length)).map fun e => .q [.q [.n e.1, srcO e.2], .n i])) := by
        simp [evF, prim, argO, envO]
      rw [evF_comp, all, Option.bind_some, evF_filter _ _ (by
        intro y hy; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy; rw [step]; rfl), List.filter_map]
      congr 3
      exact List.filter_congr fun e _ => by rw [Function.comp, step, holds_tv]
    have val : evF (eqF (.comp (.sel 1) (.sel 1)) (.const (.a "val"))) (.q [argO (.var i), .q (envO B (rowSrcs B.length))]) = some F := rfl
    have e := env_found i B (rowSrcs B.length) (by simp [rowSrcs])
    generalize hf : Form.comp (.filter _) _ = found at look
    unfold readOut
    simp only [hf]
    rw [evF_cond_F _ _ _ _ val]
    cases h : B.idxOf? i with
    | none =>
      rw [h] at e
      rw [show (B.zip (rowSrcs B.length)).filter (·.1 == i) = [] from e, List.map_nil] at look
      rw [evF_cond_T _ _ _ _ (by rw [evF_comp, look]; rfl)]
      simp [evF_const, outF, h, found?]
    | some k =>
      rw [h] at e
      obtain ⟨more, e⟩ := e
      have hk : k < B.length := (List.getElem?_eq_some_iff.mp (JoinForm.idxOf?_get h)).1
      have hs : (rowSrcs B.length)[k]?.getD (.row 0) = .row k := by simp [rowSrcs, hk]
      rw [e, hs, List.map_cons] at look
      rw [evF_cond_F _ _ _ _ (by rw [evF_comp, look]; rfl)]
      simp [evF_listF, evF_comp, look, evF_sel, srcO, outF, h, found?, Form.lam]

/-- What a comparison asks: whether of its first value alone, as a data type is asked, and the function that answers it. -/
def askOf (c : Comp) : Bool × Form := match c.op, c.b with
  | .typed, .val t => (true, DataTypes.typeF t)
  | .untyped, .val t => (true, .comp (.prim "not") (DataTypes.typeF t))
  | op, _ => (false, Compare.holdsF op)
/-- The operators by name, each with what answers it, and the data types that have a shape. -/
def opsTable : List (String × Form) := [Op.lt, .le, .gt, .ge, .eq, .ne, .same, .other, .typed, .untyped].map fun o => (opTag o, Compare.holdsF o)
def typesTable : List (String × Form) := (DataTypes.shapes.flatMap (·.1)).map fun t => (t, DataTypes.typeF t)
/-- What a comparison asks, by name: an operator, or whether a value is of a data type. -/
def askO (c : Comp) : Obj := match c.op, c.b with
  | .typed, .val t => .q [.a "is", .a t]
  | .untyped, .val t => .q [.a "is not", .a t]
  | op, _ => .q [.a "op", .a (opTag op)]
def cmpO (c : Comp) : Obj := .q [argO c.a, argO c.b, tv (askOf c).1, askO c]

/-- Over ⟨kind, name⟩: the function that a table gives for the name, and where it has none, the one given. -/
def lookF (table : List (String × Form)) (none' : Form) : Form :=
  .comp (.cond (.prim "null") (.const none'.lam) (.comp (.sel 2) (.comp (.sel 2) (.sel 1))))
    (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))) (.comp (.prim "distl")
      (.pair (.sel 2) (.const (.q (table.map fun (n, f) => .q [.a n, f.lam]))))))

theorem evF_lookF (table : List (String × Form)) (none' : Form) (kind name : String) :
    evF (lookF table none') (.q [.a kind, .a name]) = some (((table.find? (·.1 == name)).map (·.2)).getD none').lam := by
  have rows : evF (.comp (.prim "distl") (.pair (.sel 2) (.const (.q (table.map fun (n, f) => .q [.a n, f.lam]))))) (.q [.a kind, .a name]) =
      some (.q (table.map fun x => .q [.a name, .q [.a x.1, x.2.lam]])) := by
    simp [evF_comp, evF_pair, evF_sel, evF_const, evF_prim, prim_distl, Function.comp_def]
  have kept : ∀ t : List (String × Form), (t.map fun x => Obj.q [.a name, .q [.a x.1, x.2.lam]]).filter
      (fun y => holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2)))) y)) =
      (t.filter (·.1 == name)).map fun x => .q [.a name, .q [.a x.1, x.2.lam]] := by
    intro t
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    show holds (some (tv (Obj.beq (.a name) (.a x.1)))) = _
    rw [holds_tv, Obj.beq, Bool.beq_comm]
  rw [lookF, evF_comp, evF_comp, rows, Option.bind_some, evF_filter _ _ (by
    intro y hy; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; rfl), kept, Option.bind_some]
  rw [← List.head?_filter]
  cases table.filter (·.1 == name) with
  | nil => rfl
  | cons x xs => rfl

/-- Over what a comparison asks, by name: the function that answers it. -/
def bAsk : Form :=
  .cond (isF "op") (lookF opsTable (.const F)) (.cond (isF "is") (lookF typesTable (.const T))
    (bComp (.const (Form.prim "not").lam) (lookF typesTable (.const T))))

theorem askF_of (c : Comp) (fa fb : Form) : askF c.op c.b fa fb = if (askOf c).1 then .comp (askOf c).2 fa else .comp (askOf c).2 (.pair fa fb) := by
  obtain ⟨op, a, b⟩ := c
  cases op <;> cases b <;> rfl

theorem ask_plain (c : Comp) : (askOf c).2 ≠ .prim "apndl" := by
  obtain ⟨op, a, b⟩ := c
  cases op <;> cases b <;> simp [askOf, Compare.holdsF, Compare.eqF, DataTypes.typeF, DataTypes.typesF, DataTypes.shapes]
  split <;> simp

/-- Over ⟨comparison, variables with their columns⟩: the test of a row that it is. -/
def bCmp : Form :=
  let bind := listF [.comp readOut (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)), .comp readOut (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)),
    .comp (.sel 3) (.sel 1), .comp bAsk (.comp (.sel 4) (.sel 1))]
  let a := Form.comp (.sel 1) (.sel 1)
  let b := Form.comp (.sel 1) (.sel 2)
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.const (con F)) (.cond (.comp (.prim "null") (.sel 2)) (.const (con F))
    (.cond (.sel 3) (bComp (.sel 4) a) (bComp (.sel 4) (bPair a b))))) bind

theorem evF_bAsk (c : Comp) : evF bAsk (askO c) = some (askOf c).2.lam := by
  have types : ∀ t : String, ((typesTable.find? (·.1 == t)).map (·.2)).getD (.const T) = DataTypes.typeF t := by
    intro t
    have look : ∀ ts : List String, (ts.map fun t => (t, DataTypes.typeF t)).find? (·.1 == t) = if t ∈ ts then some (t, DataTypes.typeF t) else none := by
      intro ts
      induction ts with
      | nil => rfl
      | cons u ts ih =>
        rw [List.map_cons, List.find?_cons]
        by_cases e : u = t
        · subst e; simp
        · have e' : ¬ t = u := fun h => e h.symm
          simp [e', ih, show (u == t) = false by simpa using e]
    rw [typesTable, look]
    split
    · rfl
    · rename_i n
      have : DataTypes.shapeOf t = none := by
        simp only [DataTypes.shapes, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
        simp [DataTypes.shapeOf, DataTypes.shapes, DataTypes.shapeIn, n]
      simp [DataTypes.typeF, this]
  have is := fun t => (evF_lookF typesTable (.const T) "is" t).trans (by rw [types])
  have isnt := fun t => (evF_lookF typesTable (.const T) "is not" t).trans (by rw [types])
  have op : ∀ o : Op, evF bAsk (.q [.a "op", .a (opTag o)]) = some (Compare.holdsF o).lam := by
    intro o
    rw [bAsk, evF_cond_T _ _ _ _ rfl, evF_lookF]
    cases o <;> rfl
  obtain ⟨o, a, b⟩ := c
  cases o <;> cases b <;> first
    | exact op _
    | (rw [askO, bAsk, evF_cond_F _ _ _ _ rfl, evF_cond_T _ _ _ _ rfl]; exact is _)
    | (rw [askO, bAsk, evF_cond_F _ _ _ _ rfl, evF_cond_F _ _ _ _ rfl]; exact ev_comp rfl (isnt _))

theorem mk_cmp (B : List Nat) (c : Comp) : Makes (.q [cmpO c, .q (envO B (rowSrcs B.length))]) bCmp (cmpF B c) := by
  have a := evF_readOut B c.a
  have b := evF_readOut B c.b
  refine .of (y := .q [found? (outF B c.a), found? (outF B c.b), tv (askOf c).1, (askOf c).2.lam]) ?_ ?_
  · simp [evF_listF, evF_comp, evF_pair, evF_sel, cmpO, a, b, evF_bAsk]
  · unfold cmpF
    cases ha : outF B c.a with
    | none => rfl
    | some fa =>
      cases hb : outF B c.b with
      | none => rfl
      | some fb =>
        simp only
        rw [askF_of]
        have one : Makes (.q [found? (some fa), found? (some fb), tv (askOf c).1, (askOf c).2.lam]) (.sel 4) (askOf c).2 := rfl
        have va : Makes (.q [found? (some fa), found? (some fb), tv (askOf c).1, (askOf c).2.lam]) (.comp (.sel 1) (.sel 1)) fa := rfl
        have vb : Makes (.q [found? (some fa), found? (some fb), tv (askOf c).1, (askOf c).2.lam]) (.comp (.sel 1) (.sel 2)) fb := rfl
        rw [Makes, evF_cond_F _ _ _ _ rfl, evF_cond_F _ _ _ _ rfl]
        exact Makes.when rfl (fun _ => one.comp va (.inr (ask_plain c))) (fun _ => one.comp (va.pair vb) (.inr (ask_plain c)))

/-- Over tests: that all of them hold of a row. -/
def bAnd : Form :=
  .comp (.insert (bComp (.const (Form.prim "and").lam) (bPair (.sel 1) (.sel 2))))
    (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [(Form.const T).lam]))))

theorem mk_cmps (B : List Nat) (cs : List Comp) : Makes (.q (cs.map fun c => (cmpF B c).lam)) bAnd (cmpsF B cs) := by
  have run : ∀ cs : List Comp, insO (evF (bComp (.const (Form.prim "and").lam) (bPair (.sel 1) (.sel 2))))
      (cs.map (fun c => (cmpF B c).lam) ++ [(Form.const T).lam]) = some (cmpsF B cs).lam := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.cons_append, insO_end, ih, Option.bind_some]
      exact ev_comp rfl (ev_pair rfl rfl)
  rw [Makes, bAnd, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  exact run cs

/-- Over ⟨comparisons, variables with their columns⟩: the function that keeps the rows which pass them. -/
def bPass : Form := .cond (.comp (.prim "null") (.sel 1)) (.const (Form.prim "id").lam) (bFilter (.comp bAnd (.comp (.alpha bCmp) (.prim "distr"))))

theorem mk_pass (B : List Nat) (cs : List Comp) : Makes (.q [.q (cs.map cmpO), .q (envO B (rowSrcs B.length))]) bPass (passF B cs) := by
  have all : evF (.comp (.alpha bCmp) (.prim "distr")) (.q [.q (cs.map cmpO), .q (envO B (rowSrcs B.length))]) =
      some (.q (cs.map fun c => (cmpF B c).lam)) := by
    have d : evF (.prim "distr") (.q [.q (cs.map cmpO), .q (envO B (rowSrcs B.length))]) =
        some (.q (cs.map fun c => .q [cmpO c, .q (envO B (rowSrcs B.length))])) := by
      rw [evF_prim, prim_distr, List.map_map]; rfl
    rw [evF_comp, d, Option.bind_some]
    exact evF_each cs fun c _ => mk_cmp B c
  have none : evF (.comp (.prim "null") (.sel 1)) (.q [.q (cs.map cmpO), .q (envO B (rowSrcs B.length))]) = some (tv cs.isEmpty) := by
    simp [evF_comp, evF_sel, evF_prim, prim_null]
  exact Makes.when none (fun _ => .lit) (fun _ => .filter (.of all (mk_cmps B cs)))

/-! ## A rule -/

def ruleO (r : JRule) : Obj :=
  .q [.a r.head, .q (r.out.map argO), .q (r.legs.map fun l => legO l), .q (r.cmps.map cmpO)]

theorem mapM_found {α : Type} (f : α → Option Form) : ∀ as : List α,
    (match as.mapM f with | some fs => (as.filterMap f).length = as.length ∧ as.filterMap f = fs | none => (as.filterMap f).length < as.length)
  | [] => ⟨rfl, rfl⟩
  | a :: as => by
    have ih := mapM_found f as
    cases h : f a with
    | none =>
      have := List.length_filterMap_le f as
      simp only [List.mapM_cons, h, Option.bind_eq_bind, Option.bind_none, List.filterMap_cons, List.length_cons]; omega
    | some x =>
      cases hs : as.mapM f with
      | none =>
        rw [hs] at ih
        simp only [List.mapM_cons, h, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_none, List.filterMap_cons, List.length_cons]
        simp only at ih; omega
      | some xs =>
        rw [hs] at ih
        simp only [List.mapM_cons, h, hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.filterMap_cons, List.length_cons]
        exact ⟨by rw [ih.1], by rw [ih.2]⟩

theorem found_eq (o : Option Form) : found? o = .q (o.toList.map Form.lam) := by cases o <;> rfl
theorem flatten_found {α : Type} (f : α → Option Form) : ∀ as : List α,
    (as.map fun a => (f a).toList.map Form.lam).flatten = (as.filterMap f).map Form.lam
  | [] => rfl
  | a :: as => by
    have ih := flatten_found f as
    cases h : f a <;> simp [h, ih]

/-! What is concluded is made over ⟨rule, ⟨variables with their columns, the legs' functions⟩, …⟩. -/

/-- Over ⟨arguments, variables with their columns⟩: what reads each of a row, for those that are bound. -/
def readAllF : Form := .comp (.prim "concat") (.comp (.alpha readOut) (.prim "distr"))

theorem evF_readAllF (B : List Nat) (as : List Arg) : evF readAllF (.q [.q (as.map argO), .q (envO B (rowSrcs B.length))]) =
    some (.q ((as.filterMap (outF B)).map Form.lam)) := by
  have this : (as.map fun a => found? (outF B a)) = (as.map fun a => (outF B a).toList.map Form.lam).map .q := by
    rw [List.map_map]; exact List.map_congr_left fun a _ => found_eq _
  rw [readAllF, evF_comp, evF_comp, evF_prim, prim_distr, Option.bind_some, List.map_map,
    show ((fun x => Obj.q [x, .q (envO B (rowSrcs B.length))]) ∘ argO) = fun a => .q [argO a, .q (envO B (rowSrcs B.length))] from rfl,
    evF_each (g := fun a => found? (outF B a)) _ fun a _ => evF_readOut B a, Option.bind_some, this, evF_prim, prim_concat, flatten_found]

/-- What reads each value concluded of a row, for those that are bound. -/
def outsF : Form := .comp readAllF (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 1) (.sel 2)))
def allOutF : Form := eqF (.comp (.prim "length") outsF) (.comp (.prim "length") (.comp (.sel 2) (.sel 1)))
/-- The function of the rows after the legs: the fact of each row that passes the comparisons. -/
def bOutRows : Form :=
  bComp (bAlpha (bList (.comp (.prim "apndl") (.pair (bConst (.comp (.sel 1) (.sel 1))) outsF))))
    (.comp bPass (.pair (.comp (.sel 4) (.sel 1)) (.comp (.sel 1) (.sel 2))))

section
variable (B : List Nat) (r : JRule) (legs fs : Obj) (more : List Obj)

/-- What a conclusion is made over. -/
def outO : Obj := .q (.q (.a r.head :: .q (r.out.map argO) :: [legs, .q (r.cmps.map cmpO)]) :: .q [.q (envO B (rowSrcs B.length)), fs] :: more)

theorem evF_outsF : evF outsF (outO B r legs fs more) = some (.q ((r.out.filterMap (outF B)).map Form.lam)) := by
  have d : evF (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 1) (.sel 2))) (outO B r legs fs more) =
      some (.q [.q (r.out.map argO), .q (envO B (rowSrcs B.length))]) := by
    simp [evF_comp, evF_pair, evF_sel, outO]
  rw [outsF, evF_comp, d, Option.bind_some, evF_readAllF]

variable {B r legs fs more}

/-- One of two, by whether every value concluded is bound. -/
theorem mk_allOut {b c g : Form} {f : List Form → Form} (hf : Makes (outO B r legs fs more) b (f (r.out.filterMap (outF B))))
    (hg : Makes (outO B r legs fs more) c g) :
    Makes (outO B r legs fs more) (.cond allOutF b c) (match r.out.mapM (outF B) with | some ws => f ws | none => g) := by
  have cases := mapM_found (outF B) r.out
  have size : evF allOutF (outO B r legs fs more) = some (tv ((r.out.filterMap (outF B)).length == r.out.length)) := by
    rw [allOutF, eqF, evF_comp, evF_pair, evF_comp, evF_outsF]
    simp [evF_comp, evF_sel, outO, evF_prim, prim, Obj.beq]
  cases m : r.out.mapM (outF B) with
  | none =>
    rw [m] at cases
    simp only at cases
    rw [show ((r.out.filterMap (outF B)).length == r.out.length) = false by simpa using Nat.ne_of_lt cases] at size
    rw [Makes, evF_cond_F _ _ _ _ size]
    exact hg
  | some ws =>
    rw [m] at cases
    obtain ⟨n, rfl⟩ := cases
    rw [show ((r.out.filterMap (outF B)).length == r.out.length) = true by simpa using n] at size
    rw [Makes, evF_cond_T _ _ _ _ size]
    exact hf

theorem mk_row : Makes (outO B r legs fs more) (bList (.comp (.prim "apndl") (.pair (bConst (.comp (.sel 1) (.sel 1))) outsF)))
    (.comp (.prim "apndl") (.pair (.const (.a r.head)) (listF (r.out.filterMap (outF B))))) := by
  rw [Makes, lam_apndl]
  refine ev_list ?_
  have hd : evF (bConst (.comp (.sel 1) (.sel 1))) (outO B r legs fs more) = some (con (.a r.head)) := ev_const rfl
  rw [evF_comp, evF_pair, hd, evF_outsF]
  rfl

theorem mk_passes : Makes (outO B r legs fs more) (.comp bPass (.pair (.comp (.sel 4) (.sel 1)) (.comp (.sel 1) (.sel 2)))) (passF B r.cmps) :=
  .of rfl (mk_pass B r.cmps)
end

/-- Over a rule: the function that answers the facts it concludes. First what its legs bind and ask is made. -/
def ruleF : Form :=
  let legs := Form.comp (chainF bLeg) (.pair (.sel 3) (.const (.q [])))
  let bound := Form.pair (.sel 1) (.pair (.comp rowEnvF (.comp (.sel 1) (.sel 2))) (.comp (.sel 2) (.sel 2)))
  .comp (.cond allOutF
      (bComp (bAlpha (bList (.comp (.prim "apndl") (.pair (bConst (.comp (.sel 1) (.sel 1))) outsF))))
        (bComp (.comp bPass (.pair (.comp (.sel 4) (.sel 1)) (.comp (.sel 1) (.sel 2))))
          (bComp (.const (Form.sel 1).lam) (bComp (.comp bChain (.comp (.sel 2) (.sel 2)))
            (.const (Form.pair (.const (.q [.q []])) (.prim "id")).lam)))))
      (.const (con (.q [])))) (.comp bound (.pair (.prim "id") legs))

/-- **A rule's function is made from the rule, by one function for all rules**: what ruleF answers of a rule's object is
the join that compileJR says. -/
theorem mk_rule (r : JRule) (h : (r.legs.flatMap (·.args)).length < 2 ^ 62) :
    Makes (ruleO r) ruleF (compileJR r) := by
  have hB : (legsB [] r.legs).length < 2 ^ 62 := by have := legsB_grow r.legs []; simp only [List.length_nil] at this; omega
  have legs : evF (.comp (chainF bLeg) (.pair (.sel 3) (.const (.q [])))) (ruleO r) =
      some (chainO (legsB [] r.legs, legForms (fun B l => legForm B l) [] r.legs)) := by
    have := evF_chainF (known := fun _ => []) (fun l B fs _ => mk_leg l [] B _) r.legs [] (by simpa using h)
    rw [evF_comp, evF_pair, evF_const]
    exact this
  have vars := evF_rowEnvF _ hB
  refine .of (y := outO (legsB [] r.legs) r (.q (r.legs.map fun l => legO l))
    (.q ((legForms (fun B l => legForm B l) [] r.legs).map Form.lam)) []) ?_ ?_
  · rw [evF_comp, evF_pair, evF_prim, prim_id, legs]
    simp [evF_pair, evF_comp, evF_sel, chainO, vars, outO, ruleO]
  · unfold compileJR
    exact mk_allOut (f := fun ws => .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a r.head)) (listF ws)))) _)
      (.comp (.alpha mk_row) (.comp mk_passes (.comp .lit (.comp (.of rfl (mk_legs r.legs [])) .lit
        (.inr (legsF_plain _ _))) (.inr (by simp))) (.inl (by simp))) (.inr (by simp))) rfl

end Core.Made
