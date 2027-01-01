import LambdaHost.Core.Aggregate
import LambdaHost.Core.MadeChange

/-! # What makes the other parts of a change's program

The reasons of a fact, the groups of an aggregate, the parts of a definition with their stages, and what the constraints
are told by: each made from an object by one function for its kind, as a join is. -/
namespace Core.Made
open JoinForm Join Change
open Reach (op bin each nilF)

/-! ## Lists of functions put together from the right -/

/-- A list put together from the right: each made by one, and the next put before what is made of those after it. -/
def rightF (one step : Form) (z : Obj) : Form :=
  .comp (.insert step) (.comp (.prim "concat") (.pair (.alpha one) (.const (.q [z]))))

theorem evF_rightF {α : Type} {one step : Form} {z : Obj} {e g : α → Obj} {r : List α → Obj} (xs : List α)
    (h1 : ∀ a ∈ xs, evF one (e a) = some (g a)) (h2 : r [] = z) (h3 : ∀ a ys, evF step (.q [g a, r ys]) = some (r (a :: ys))) :
    evF (rightF one step z) (.q (xs.map e)) = some (r xs) := by
  have run : ∀ ys : List α, insO (evF step) (ys.map g ++ [z]) = some (r ys) := by
    intro ys
    induction ys with
    | nil => rw [h2]; rfl
    | cons a ys ih => rw [List.map_cons, List.cons_append, insO_end, ih, Option.bind_some, h3]
  rw [rightF, evF_comp, evF_comp, evF_pair, evF_each _ h1, evF_const]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  exact run xs

/-- The functions whose answers are put one after another (catF), from what makes each. -/
def bCat (one : Form) : Form := rightF one (bComp (.const (Form.prim "concat").lam) (bPair (.sel 1) (.sel 2))) (Form.const (.q [])).lam

theorem mk_cat {α : Type} {one : Form} {e : α → Obj} {g : α → Form} (xs : List α) (h : ∀ a ∈ xs, Makes (e a) one (g a)) :
    Makes (.q (xs.map e)) (bCat one) (Core.catF (xs.map g)) :=
  evF_rightF (g := fun a => (g a).lam) (r := fun ys => (Core.catF (ys.map g)).lam) xs h rfl fun a ys => by
    rw [List.map_cons, Core.catF, lam_comp _ _ (.inr (by simp))]
    exact ev_comp rfl (ev_pair rfl rfl)

/-- A function before a list of functions. -/
theorem Makes.apndl {x : Obj} {a s f : Form} {fs : List Form} (h : Makes x a f) (hs : evF s x = some (.q (fs.map Form.lam))) :
    Makes x (bList (.comp (.prim "apndl") (.pair a s))) (.comp (.prim "apndl") (.pair f (listF fs))) := by
  rw [Makes, lam_apndl]
  refine ev_list ?_
  rw [Makes] at h
  rw [evF_comp, evF_pair, h, hs]; rfl

theorem listF_ne_pair (fs : List Form) (a b : Form) : listF fs ≠ .pair a b := by cases fs <;> simp [listF]
theorem joinF_ne_pair (E : Setting) (q : JRule) (a b : Form) : Change.joinF E q ≠ .pair a b := by
  unfold Change.joinF
  split
  · simp [nilF]
  · simp only
    split <;> simp [nilF]

/-! ## The reasons of a fact -/

def factO (k : String) (as : List Arg) : Obj := .q [.a k, .q (as.map argO)]
/-- The facts that an inference reads of the store: what its rule's said legs say. -/
def premises (E : Setting) (r : JRule) : List Leg := (saidOf r).filter (!E.lits.contains ·.ft)
def whyO (E : Setting) (text : String) (r : JRule) : Obj :=
  .q [joinO E (heldR r), .q ((premises E r).map fun l => factO l.ft l.args), .a text, factO r.head r.out]

/-- A fact of a row, where the row binds all it says. -/
def factOf (B : List Nat) (k : String) (as : List Arg) : Option Form := (as.mapM (outF B)).map fun fs => listF (.const (.a k) :: fs)

/-- Over ⟨a fact's fact type and arguments, variables with their columns⟩: the function of a row that answers the fact. -/
def bFact : Form :=
  let outs := Form.comp readAllF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))
  .cond (eqF (.comp (.prim "length") outs) (.comp (.prim "length") (.comp (.sel 2) (.sel 1))))
    (listF [bList (.comp (.prim "apndl") (.pair (bConst (.comp (.sel 1) (.sel 1))) outs))]) (.const (.q []))

theorem evF_bFact (B : List Nat) (k : String) (as : List Arg) :
    evF bFact (.q [factO k as, .q (envO B (rowSrcs B.length))]) = some (found? (factOf B k as)) := by
  have outs : evF (.comp readAllF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))) (.q [factO k as, .q (envO B (rowSrcs B.length))]) =
      some (.q ((as.filterMap (outF B)).map Form.lam)) := by
    rw [evF_comp, show evF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)) (.q [factO k as, .q (envO B (rowSrcs B.length))]) =
      some (.q [.q (as.map argO), .q (envO B (rowSrcs B.length))]) from rfl, Option.bind_some, evF_readAllF]
  have size : evF (eqF (.comp (.prim "length") (.comp readAllF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))) (.comp (.prim "length") (.comp (.sel 2) (.sel 1))))
      (.q [factO k as, .q (envO B (rowSrcs B.length))]) = some (tv ((as.filterMap (outF B)).length == as.length)) := by
    rw [eqF, evF_comp, evF_pair, evF_comp, outs]
    simp [evF_comp, evF_sel, factO, evF_prim, prim, Obj.beq]
  have cases := mapM_found (outF B) as
  unfold factOf
  cases m : as.mapM (outF B) with
  | none =>
    rw [m] at cases
    simp only at cases
    rw [show ((as.filterMap (outF B)).length == as.length) = false by simpa using Nat.ne_of_lt cases] at size
    rw [bFact, evF_cond_F _ _ _ _ size]; rfl
  | some ws =>
    rw [m] at cases
    obtain ⟨n, rfl⟩ := cases
    rw [show ((as.filterMap (outF B)).length == as.length) = true by simpa using n] at size
    have one : Makes (.q [factO k as, .q (envO B (rowSrcs B.length))]) (bList (.comp (.prim "apndl") (.pair (bConst (.comp (.sel 1) (.sel 1)))
        (.comp readAllF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))) (listF (.const (.a k) :: as.filterMap (outF B))) :=
      Makes.apndl (.const rfl) outs
    rw [Makes] at one
    rw [bFact, evF_cond_T _ _ _ _ size, evF_listF]
    simp only [List.mapM_cons, List.mapM_nil, one]
    rfl

/-- Over ⟨what a join's conclusions are made over, the reason's object⟩: the fact concluded and the facts read, those of them
that a row binds. -/
def factsOf : Form :=
  .comp (.prim "concat") (.comp (.alpha bFact) (.comp (.prim "distr") (.pair (.comp (.prim "apndl") (.pair (.comp (.sel 4) (.sel 2)) (.comp (.sel 2) (.sel 2))))
    (.comp (.sel 1) (.comp (.sel 2) (.sel 1))))))

/-- Over a rule read from its own conclusion, the facts it reads, its sentence and its conclusion (whyO): the function that
answers each inference that concludes a fact. -/
def whysF : Form :=
  let all := eqF (.comp (.prim "length") factsOf) (.comp (.prim "length") (.comp (.prim "apndl") (.pair (.comp (.sel 4) (.sel 2)) (.comp (.sel 2) (.sel 2)))))
  let pass := Form.comp bPass (.pair (.comp (.sel 4) (.sel 1)) (.comp (.sel 1) (.sel 2)))
  let told := bList (listF [bList (.comp (.prim "tl") factsOf), bConst (.comp (.sel 3) (.sel 2)), .comp (.sel 1) factsOf])
  .cond (.comp (.comp (.prim "null") (.sel 3)) (.sel 1)) (.const (Form.const (.q [])).lam)
    (.comp (.cond all (bComp (bAlpha told) (bComp (.comp pass (.sel 1)) (.comp bRowsFrom (.sel 1)))) (.const (Form.const (.q [])).lam))
      (.pair (.comp boundF (.sel 1)) (.prim "id")))

theorem mk_why (E : Setting) (text : String) (r : JRule) (h : ((heldR r).legs.flatMap (·.args)).length < 2 ^ 62) :
    Makes (whyO E text r) whysF (whyF E text r) := by
  cases hq : (heldR r).legs with
  | nil =>
    have e : whyF E text r = .const (.q []) := by unfold whyF; simp only [hq]; rfl
    have n : evF (.comp (.comp (.prim "null") (.sel 3)) (.sel 1)) (whyO E text r) = some T := by
      rw [evF_comp, show evF (.sel 1) (whyO E text r) = some (joinO E (heldR r)) from rfl, Option.bind_some, evF_legs_null E _ hq]
    rw [e, Makes, whysF, evF_cond_T _ _ _ _ n]; rfl
  | cons l ls =>
    have n : evF (.comp (.comp (.prim "null") (.sel 3)) (.sel 1)) (whyO E text r) = some F := by
      rw [evF_comp, show evF (.sel 1) (whyO E text r) = some (joinO E (heldR r)) from rfl, Option.bind_some, evF_legs_some E hq]
    let Bs := legsB (nextB [] l) ls
    have e : whyF E text r = (match factOf Bs r.head r.out, (premises E r).mapM (fun s => factOf Bs s.ft s.args) with
        | some h, some ps => .comp (.alpha (listF [listF ps, .const (.a text), h])) (.comp (passF Bs (heldR r).cmps) (rowsFromF E l ls))
        | _, _ => .const (.q [])) := by
      unfold whyF; simp only [hq]; rfl
    rw [e, Makes, whysF, evF_cond_F _ _ _ _ n]
    let Y : Obj := .q [fromO E (heldR r) l ls, whyO E text r]
    refine Makes.of (y := Y) ?_ ?_
    · rw [evF_pair, evF_comp, show evF (.sel 1) (whyO E text r) = some (joinO E (heldR r)) from rfl, Option.bind_some, evF_boundF E hq h]; rfl
    -- the facts as one list, the conclusion first
    let all : List (String × List Arg) := (r.head, r.out) :: (premises E r).map fun s => (s.ft, s.args)
    have listed : evF (.comp (.prim "apndl") (.pair (.comp (.sel 4) (.sel 2)) (.comp (.sel 2) (.sel 2)))) Y = some (.q (all.map fun x => factO x.1 x.2)) := by
      simp [evF_comp, evF_pair, evF_sel, Y, whyO, evF_prim, prim_apndl, all, Function.comp_def]
    have facts : evF factsOf Y = some (.q ((all.filterMap fun x => factOf Bs x.1 x.2).map Form.lam)) := by
      have env : evF (.comp (.sel 1) (.comp (.sel 2) (.sel 1))) Y = some (.q (envO Bs (rowSrcs Bs.length))) := rfl
      have this : (all.map fun x => found? (factOf Bs x.1 x.2)) = (all.map fun x => (factOf Bs x.1 x.2).toList.map Form.lam).map .q := by
        rw [List.map_map]; exact List.map_congr_left fun a _ => found_eq _
      rw [factsOf, evF_comp, evF_comp, evF_comp, evF_pair, listed, env]
      simp only [Option.bind_some]
      rw [evF_prim, prim_distr, Option.bind_some, List.map_map, show ((fun x => Obj.q [x, .q (envO Bs (rowSrcs Bs.length))]) ∘ fun x : String × List Arg => factO x.1 x.2) =
          fun x => .q [factO x.1 x.2, .q (envO Bs (rowSrcs Bs.length))] from rfl,
        evF_each (g := fun x => found? (factOf Bs x.1 x.2)) _ fun x _ => evF_bFact Bs x.1 x.2, Option.bind_some, this, evF_prim, prim_concat,
        flatten_found fun x : String × List Arg => factOf Bs x.1 x.2]
    have size : evF (eqF (.comp (.prim "length") factsOf) (.comp (.prim "length") (.comp (.prim "apndl") (.pair (.comp (.sel 4) (.sel 2)) (.comp (.sel 2) (.sel 2)))))) Y =
        some (tv ((all.filterMap fun x => factOf Bs x.1 x.2).length == all.length)) := by
      rw [eqF, evF_comp, evF_pair, evF_comp, facts, evF_comp, listed]
      simp [evF_prim, prim, Obj.beq]
    have cases := mapM_found (fun x : String × List Arg => factOf Bs x.1 x.2) all
    have same : all.mapM (fun x => factOf Bs x.1 x.2) = (factOf Bs r.head r.out).bind fun h =>
        ((premises E r).mapM fun s => factOf Bs s.ft s.args).map fun ps => h :: ps := by
      simp only [all, List.mapM_cons, List.mapM_map, Option.bind_eq_bind, Option.pure_def]
      cases factOf Bs r.head r.out with
      | none => rfl
      | some h => simp only [Option.bind_some, Function.comp_def]; cases (premises E r).mapM fun s => factOf Bs s.ft s.args <;> rfl
    have empty (m : all.mapM (fun x => factOf Bs x.1 x.2) = none) : evF (eqF (.comp (.prim "length") factsOf) (.comp (.prim "length")
        (.comp (.prim "apndl") (.pair (.comp (.sel 4) (.sel 2)) (.comp (.sel 2) (.sel 2)))))) Y = some F := by
      rw [m] at cases
      simp only at cases
      rw [size, show ((all.filterMap fun x => factOf Bs x.1 x.2).length == all.length) = false by simpa using Nat.ne_of_lt cases]; rfl
    cases hh : factOf Bs r.head r.out with
    | none =>
      rw [hh, Option.bind_none] at same
      rw [Makes, evF_cond_F _ _ _ _ (empty same)]; rfl
    | some c =>
      cases hp : (premises E r).mapM fun s => factOf Bs s.ft s.args with
      | none =>
        rw [hh, hp] at same
        rw [Makes, evF_cond_F _ _ _ _ (empty same)]; rfl
      | some ps =>
        rw [hh, hp] at same
        simp only [Option.bind_some, Option.map_some] at same
        rw [same] at cases
        obtain ⟨len, found⟩ := cases
        rw [found] at facts len
        rw [found, show ((c :: ps).length == all.length) = true by simpa using len] at size
        rw [Makes, evF_cond_T _ _ _ _ size]
        have psF : Makes Y (bList (.comp (.prim "tl") factsOf)) (listF ps) := Makes.list (by rw [evF_comp, facts]; rfl)
        have cF : Makes Y (.comp (.sel 1) factsOf) c := by rw [Makes, evF_comp, facts]; rfl
        exact Makes.comp (.alpha (.list (Makes.cons psF (Makes.cons (.const rfl) (Makes.cons cF Makes.nil)))))
          (.comp (.of (y := fromO E (heldR r) l ls) rfl mk_passes) (.of (y := fromO E (heldR r) l ls) rfl (mk_rowsFrom E _ l ls)) (.inl (by simp [rowsFromF])))
          (.inr (by simp))

/-! ## Aggregates -/

section
open Agg
variable (a : ARule)

def nums (xs : List Nat) : Obj := .q (xs.map .n)
/-- The columns of a row's key, and of what a function is applied to, counted from 1. -/
def keyCols (n : Nat) : List Nat := (List.range n).map (· + 1)
def inputCols : List Nat := (List.range (a.jr.out.length - a.nkey)).map (a.nkey + · + 1)
/-- The columns of a key that stand before the value in the head, and those after it. -/
def beforeCols : List Nat := (List.range (min a.pos a.nkey)).map (· + 1)
def afterCols : List Nat := (List.range (a.nkey - a.pos)).map (a.pos + · + 1)

/-- An aggregate: its head, its key's columns, the function's, the key's before the value and after it, the value's
column, whether each row is a group, its fold, and its join. -/
def aggO : Obj :=
  .q [.a a.head, nums (keyCols a.nkey), nums (inputCols a), nums (beforeCols a), nums (afterCols a), .n (a.nkey + 1), tv a.op.single,
    a.fold.lam, ruleO a.jr]

def bKey : Form := bList (.sel 2)
def bPlace : Form :=
  let ofKey := Form.alpha (bComp (.prim "id") (.const (.n 1)))
  .comp (.prim "concat") (.pair (.comp ofKey (.sel 4)) (.comp (.prim "apndl") (.pair (.const (.n 2)) (.comp ofKey (.sel 5)))))
/-- The function of ⟨key, value⟩ that answers the head's fact. -/
def bHead : Form := bList (.comp (.prim "apndl") (.pair (bConst (.sel 1)) bPlace))
def bRows : Form := bComp (.const onceF.lam) (bComp (.const (Form.alpha (.prim "tl")).lam) (.comp ruleF (.sel 9)))
def bCalc : Form :=
  let one := bComp (bCond (.const (Form.comp (.prim "eq") (.pair (.sel 2) (.const (.q [])))).lam) (.const (Form.const (.q [])).lam)
    (bList (listF [bHead]))) (bPair bKey (bComp (.sel 8) (bList (.sel 3))))
  bComp (.const (Form.prim "concat").lam) (bComp (bAlpha one) bRows)
def bGroups : Form :=
  let col := bComp (.sel 6) (.const (.n 2))
  let fact := fun vals => bComp bHead (bPair (.const (Form.sel 1).lam) (bComp (.sel 8) vals))
  let keyed := bComp (.const (Form.prim "distr").lam) (bPair (.const (Form.sel 1).lam) (bComp (.const (Form.prim "theta:keyed").lam)
    (bPair (.const (Form.const (.n 1)).lam) (bComp (bAlpha (bPair bKey (.const (Form.prim "id").lam))) (.const (Form.sel 2).lam)))))
  let byKey := bComp (bAlpha col) (.const (Form.prim "theta:at_key").lam)
  let among := bComp (bAlpha col) (bComp (bFilter (bComp (.const (Form.prim "eq").lam) (bPair (.const (Form.sel 1).lam) (bComp bKey (.const (Form.sel 2).lam)))))
    (.const (Form.prim "distl").lam))
  bComp (bCond (.const fitsF.lam) (bComp (bAlpha (fact byKey)) keyed) (bComp (bAlpha (fact among)) (.const (Form.prim "distr").lam)))
    (bComp (bPair (bComp (.const onceF.lam) (bAlpha bKey)) (.const (Form.prim "id").lam)) bRows)
/-- Over an aggregate: the function that answers its facts of a population. -/
def aggM : Form := .cond (.sel 7) bCalc bGroups

theorem sels_lam (xs : List Nat) : nums xs = .q ((xs.map Form.sel).map Form.lam) := by simp [nums, Form.lam, Function.comp_def]

theorem mk_key : Makes (aggO a) bKey (Agg.keyF a.nkey) := by
  have : Agg.keyF a.nkey = listF ((keyCols a.nkey).map .sel) := by simp [Agg.keyF, keyCols, Function.comp_def]
  rw [this]; exact Makes.list (by rw [← sels_lam]; rfl)
theorem mk_inputs : Makes (aggO a) (bList (.sel 3)) (inputsF a) := by
  have : inputsF a = listF ((inputCols a).map .sel) := by simp [inputsF, inputCols, Function.comp_def]
  rw [this]; exact Makes.list (by rw [← sels_lam]; rfl)

theorem evF_ofKey (xs : List Nat) : evF (.alpha (bComp (.prim "id") (.const (.n 1)))) (nums xs) =
    some (.q ((xs.map fun i => Form.comp (.sel i) (.sel 1)).map Form.lam)) := by
  rw [nums, evF_each (g := fun i => cmp (.n i) (.n 1)) _ fun i _ => ev_comp (by rw [evF_prim, prim_id]) rfl, List.map_map]
  rfl

def placed : List Form := (beforeCols a).map (fun i => Form.comp (.sel i) (.sel 1)) ++ .sel 2 :: (afterCols a).map fun i => Form.comp (.sel i) (.sel 1)
theorem evF_bPlace : evF bPlace (aggO a) = some (.q ((placed a).map Form.lam)) := by
  have b : evF (.comp (.alpha (bComp (.prim "id") (.const (.n 1)))) (.sel 4)) (aggO a) =
      some (.q (((beforeCols a).map fun i => Form.comp (.sel i) (.sel 1)).map Form.lam)) := by rw [evF_comp]; exact evF_ofKey (beforeCols a)
  have c : evF (.comp (.alpha (bComp (.prim "id") (.const (.n 1)))) (.sel 5)) (aggO a) =
      some (.q (((afterCols a).map fun i => Form.comp (.sel i) (.sel 1)).map Form.lam)) := by rw [evF_comp]; exact evF_ofKey (afterCols a)
  rw [bPlace, evF_comp, evF_pair, b, evF_comp, evF_pair, c]
  simp [evF_const, evF_prim, prim_apndl, prim_concat2, placed, Form.lam]

theorem mk_head : Makes (aggO a) bHead (.comp (.prim "apndl") (.pair (.const (.a a.head)) (placeF a))) := by
  have : placeF a = listF (placed a) := by simp [placeF, placed, beforeCols, afterCols, Function.comp_def, Nat.add_assoc]
  rw [this]; exact Makes.apndl (.const rfl) (evF_bPlace a)

variable (h : (a.jr.legs.flatMap (·.args)).length < 2 ^ 62)
include h

theorem mk_rows : Makes (aggO a) bRows (aRowsF a) :=
  .comp .lit (.comp .lit (.of rfl (mk_rule a.jr h)) (.inr (by simp))) (.inr (by simp [onceF]))

theorem mk_calc : Makes (aggO a) bCalc (calcF a) :=
  .comp .lit (.comp (.alpha (.comp (.cond .lit .lit (.list (Makes.cons (mk_head a) Makes.nil)))
    (.pair (mk_key a) (.comp (show Makes _ (.sel 8) a.fold from rfl) (mk_inputs a) (.inl (listF_ne_pair _)))) (.inr (by simp)))) (mk_rows a h) (.inr (by simp))) (.inr (by simp))

theorem mk_groups : Makes (aggO a) bGroups (groupsF a) := by
  have col : Makes (aggO a) (bComp (.sel 6) (.const (.n 2))) (.comp (.sel (a.nkey + 1)) (.sel 2)) :=
    .comp (show Makes _ (.sel 6) (.sel (a.nkey + 1)) from rfl) (show Makes _ (.const (.n 2)) (.sel 2) from rfl)
  have fact : ∀ {b f : Form}, Makes (aggO a) b f → (∀ x y, f ≠ .pair x y) →
      Makes (aggO a) (bComp bHead (bPair (.const (Form.sel 1).lam) (bComp (.sel 8) b)))
        (.comp (.comp (.prim "apndl") (.pair (.const (.a a.head)) (placeF a))) (.pair (.sel 1) (.comp a.fold f))) :=
    fun hb hp => .comp (mk_head a) (.pair .lit (.comp (show Makes _ (.sel 8) a.fold from rfl) hb (.inl hp))) (.inr (by simp))
  have keyed : Makes (aggO a) _ (keyedRowsF a.nkey) :=
    .comp .lit (.pair .lit (.comp .lit (.pair .lit (.comp (.alpha (.pair (mk_key a) .lit)) .lit)) (.inr (by simp)))) (.inr (by simp))
  have byKey : Makes (aggO a) _ (valsKF a.nkey) := .comp (.alpha col) (.lit (f := .prim "theta:at_key"))
  have among : Makes (aggO a) _ (valsF a.nkey) :=
    .comp (.alpha col) (.comp (.filter (.comp (.lit (f := .prim "eq")) (.pair (.lit (f := .sel 1)) (.comp (mk_key a) (.lit (f := .sel 2)))) (.inr (by simp)))) (.lit (f := .prim "distl")))
  exact .comp (.cond .lit (.comp (.alpha (fact byKey (by simp [valsKF]))) keyed (.inr (by simp)))
      (.comp (.alpha (fact among (by simp [valsF]))) .lit))
    (.comp (.pair (.comp .lit (.alpha (mk_key a))) .lit) (mk_rows a h) (.inr (by simp))) (.inr (by simp))

/-- **An aggregate's function is made from it, by one function for all aggregates.** -/
theorem mk_agg : Makes (aggO a) aggM (aggF a) := by
  unfold aggF
  exact .when rfl (fun _ => mk_calc a h) (fun _ => mk_groups a h)
end

theorem aggF_ne (a : Agg.ARule) : Agg.aggF a ≠ .prim "apndl" := by unfold Agg.aggF; split <;> simp [Agg.calcF, Agg.groupsF]

/-! ## The parts of a definition -/

/-- The groups of an aggregate that a leg's facts name. -/
def foldO (E : Setting) (a : Agg.ARule) (seed : Leg) : Obj := .q [aggO (ofRows a), joinO E (seedR a.jr seed)]
def foldM : Form := bComp (.comp aggM (.sel 1)) (.comp joinsF (.sel 2))

theorem mk_fold (E : Setting) (a : Agg.ARule) (seed : Leg) (h : ((ofRows a).jr.legs.flatMap (·.args)).length < 2 ^ 62)
    (h' : ((seedR a.jr seed).legs.flatMap (·.args)).length < 2 ^ 62) : Makes (foldO E a seed) foldM (Change.foldF E a seed) :=
  .comp (.of rfl (mk_agg _ h)) (.of rfl (mk_join E _ h')) (.inr (aggF_ne _))

/-- Over ⟨fact type, the name that answers its facts with a value at a role⟩: the function over ⟨values, state⟩ that answers
those the state holds. -/
def bAtRole (ft name : Form) : Form :=
  bComp (.const (Form.prim "change:held").lam) (bList (listF [.const (Form.sel 2).lam, bConst ft, bComp (.const (Form.prim "change:ask").lam)
    (bList (listF [.const (Form.sel 1).lam, .const (Form.comp (.sel 1) (.sel 2)).lam, bConst ft, name]))]))
def roleO (k : String) (j : Nat) : Obj := primO (Sql.roleName Sql.manyAt k (j + 1))

theorem mk_atRole {x : Obj} {ft name : Form} {k : String} {j : Nat} (hf : evF ft x = some (.a k)) (hn : evF name x = some (roleO k j)) :
    Makes x (bAtRole ft name) (atF k (some j)) :=
  .comp .lit (.list (Makes.cons .lit (Makes.cons (.const hf) (Makes.cons (.comp .lit (.list (Makes.cons .lit (Makes.cons .lit (Makes.cons (.const hf)
    (Makes.cons (f := .prim (Sql.roleName Sql.manyAt k (j + 1))) hn Makes.nil)))))) Makes.nil)))) (.inr (by simp))

/-- The function that leaves of a list what another list holds. -/
def bMinus (a b : Form) : Form := bComp (.const diffF.lam) (bPair a b)
theorem mk_minus {x : Obj} {a b f g : Form} (ha : Makes x a f) (hb : Makes x b g) : Makes x (bMinus a b) (.comp diffF (.pair f g)) :=
  .comp .lit (.pair ha hb) (.inr (by simp [diffF]))

/-- Over what a role that is owed is made from: the function of the instances that do not play it. -/
def bLacks (ft name col : Form) : Form := bMinus (.const (Form.sel 1).lam) (bComp (bAlpha col) (bAtRole ft name))
def lacksOf (k : String) (j : Nat) : Form := .comp diffF (.pair (.sel 1) (.comp (.alpha (.sel (j + 2))) (atF k (some j))))
theorem mk_lacks {x : Obj} {ft name col : Form} {k : String} {j : Nat} (hf : evF ft x = some (.a k)) (hn : evF name x = some (roleO k j))
    (hc : evF col x = some (.n (j + 2))) : Makes x (bLacks ft name col) (lacksOf k j) :=
  mk_minus .lit (.comp (.alpha (f := .sel (j + 2)) hc) (mk_atRole hf hn) (.inr (by simp)))

/-- A constraint's facts of the instances given. -/
def bMark (h : Form) : Form := bAlpha (bList (listF [bConst h, .const (Form.prim "id").lam]))
theorem mk_mark {x : Obj} {h : Form} {c : String} (hh : evF h x = some (.a c)) :
    Makes x (bMark h) (.alpha (listF [.const (.a c), .prim "id"])) := .alpha (.list (Makes.cons (.const hh) (Makes.cons .lit Makes.nil)))

/-- Over ⟨facts, state⟩: ⟨the facts' values in a column, state⟩. -/
def playersOf (p : Nat) : Form := .pair (.comp (.prim "dedup") (.comp (.alpha (.sel (p + 2))) (.sel 1))) (.sel 2)
def bPlayers (col : Form) : Form :=
  bPair (bComp (.const (Form.prim "dedup").lam) (bComp (bAlpha col) (.const (Form.sel 1).lam))) (.const (Form.sel 2).lam)
theorem mk_players {x : Obj} {col : Form} {p : Nat} (hc : evF col x = some (.n (p + 2))) : Makes x (bPlayers col) (playersOf p) :=
  .pair (.comp .lit (.comp (.alpha (f := .sel (p + 2)) hc) .lit (.inr (by simp)))) .lit

def partO (E : Setting) : Part → Obj
  | .joins q only => .q [.a "joins", joinO E q, .q (only.toList.map Form.lam)]
  | .groups a head => .q [.a "groups", foldO E a head]
  | .given f => .q [.a "given", f.lam]
  | .owes name p => .q [.a "owes", primO name, .n (p + 2)]
  | .lacks h k j => .q [.a "lacks", .a h, .a k, roleO k j, .n (j + 2)]

/-- What is asked of a part: lists that a place can count, and a definition of its own for what is owed. -/
def Sized (q : JRule) : Prop := (q.legs.flatMap (·.args)).length < 2 ^ 62
def PartOk : Part → Prop
  | .joins q _ => Sized q
  | .groups a head => Sized (ofRows a).jr ∧ Sized (seedR a.jr head)
  | .owes name _ => name ≠ "apndl"
  | _ => True

def bDiffs (f : Form) : Form :=
  bComp (bMinus (.const (Form.sel 1).lam) (.const (Form.comp diffF (.pair (.sel 1) (.sel 2))).lam)) (bPair (.const (Form.sel 1).lam) f)
/-- Over a part: its function, over ⟨facts, state⟩. -/
def partM : Form :=
  .cond (isF "joins") (.cond (.comp (.prim "null") (.sel 3)) (.comp joinsF (.sel 2)) (bComp (.comp (.sel 1) (.sel 3)) (.comp joinsF (.sel 2))))
    (.cond (isF "groups") (bDiffs (.comp foldM (.sel 2)))
      (.cond (isF "given") (.sel 2)
        (.cond (isF "owes") (bComp (.sel 2) (bPlayers (.sel 3)))
          (bComp (bComp (bMark (.sel 2)) (bLacks (.sel 3) (.sel 4) (.sel 5))) (bPlayers (.sel 5))))))

theorem evF_is (kind k : String) (xs : List Obj) : evF (isF kind) (.q (.a k :: xs)) = some (tv (k == kind)) := by
  simp [isF, eqF, evF_comp, evF_pair, evF_sel, evF_const, evF_prim, prim, Obj.beq]

theorem diffF_ne (a b : Form) : diffF ≠ .pair a b := by simp [diffF]

theorem mk_part (E : Setting) (p : Part) (h : PartOk p) : Makes (partO E p) partM (p.form E) := by
  cases p with
  | joins q only =>
    rw [Makes, partM, partO, evF_cond_T _ _ _ _ (evF_is "joins" "joins" _)]
    cases only with
    | none => rw [evF_cond_T _ _ _ _ rfl]; exact Makes.of rfl (mk_join E q h)
    | some o =>
      rw [evF_cond_F _ _ _ _ rfl]
      exact Makes.comp (show Makes _ (.comp (.sel 1) (.sel 3)) o from rfl) (.of rfl (mk_join E q h)) (.inl (joinF_ne_pair E q))
  | groups a head =>
    rw [Makes, partM, partO, evF_cond_F _ _ _ _ (evF_is "joins" "groups" _), evF_cond_T _ _ _ _ (evF_is "groups" "groups" _)]
    exact Makes.comp (mk_minus .lit .lit) (.pair .lit (.of rfl (mk_fold E a head h.1 h.2))) (.inr (by simp))
  | given f =>
    rw [Makes, partM, partO, evF_cond_F _ _ _ _ (evF_is "joins" "given" _), evF_cond_F _ _ _ _ (evF_is "groups" "given" _),
      evF_cond_T _ _ _ _ (evF_is "given" "given" _)]; rfl
  | owes name p =>
    rw [Makes, partM, partO, evF_cond_F _ _ _ _ (evF_is "joins" "owes" _), evF_cond_F _ _ _ _ (evF_is "groups" "owes" _),
      evF_cond_F _ _ _ _ (evF_is "given" "owes" _), evF_cond_T _ _ _ _ (evF_is "owes" "owes" _)]
    exact Makes.comp (show Makes _ (.sel 2) (.prim name) from rfl) (mk_players rfl) (.inr (by simpa [PartOk] using h))
  | lacks h k j =>
    rw [Makes, partM, partO, evF_cond_F _ _ _ _ (evF_is "joins" "lacks" _), evF_cond_F _ _ _ _ (evF_is "groups" "lacks" _),
      evF_cond_F _ _ _ _ (evF_is "given" "lacks" _), evF_cond_F _ _ _ _ (evF_is "owes" "lacks" _)]
    exact Makes.comp (.comp (mk_mark rfl) (mk_lacks rfl rfl rfl) (.inr (by simp))) (mk_players rfl) (.inr fun h => nomatch h)

/-! ## The stages of a definition -/

/-- The parts of each stage, as an object. -/
def stagesO (E : Setting) (ss : List (Nat × List Part)) : Obj := .q (ss.map fun (n, ps) => .q [.n n, .q (ps.map (partO E))])
/-- Over the stages: the function over ⟨facts, ⟨stage, state⟩⟩ that answers what the parts of that stage do. -/
def stagesM : Form :=
  rightF (.pair (.sel 1) (.comp (bCat partM) (.sel 2)))
    (bCond (bComp (.const (Form.prim "eq").lam) (bPair (.const (Form.comp (.sel 1) (.sel 2)).lam) (bConst (.comp (.sel 1) (.sel 1)))))
      (bComp (.comp (.sel 2) (.sel 1)) (.const (Form.pair (.sel 1) (.comp (.sel 2) (.sel 2))).lam)) (.sel 2)) (Form.const (.q [])).lam

theorem catF_ne (fs : List Form) : Core.catF fs ≠ .prim "apndl" := by cases fs <;> simp [Core.catF]

theorem mk_stages (E : Setting) (ss : List (Nat × List Part)) (h : ∀ s ∈ ss, ∀ p ∈ s.2, PartOk p) :
    Makes (stagesO E ss) stagesM (stagesF (ss.map fun (n, ps) => (n, ps.map (·.form E)))) := by
  refine evF_rightF (e := fun s : Nat × List Part => .q [.n s.1, .q (s.2.map (partO E))])
    (g := fun s => .q [.n s.1, (Core.catF (s.2.map (·.form E))).lam])
    (r := fun ss => (stagesF (ss.map fun (n, ps) => (n, ps.map (·.form E)))).lam) ss (fun s hs => ?_) rfl fun s ys => ?_
  · have := mk_cat (one := partM) (e := partO E) (g := (·.form E)) s.2 fun p hp => mk_part E p (h s hs p hp)
    rw [Makes] at this
    rw [evF_pair, evF_comp, show evF (.sel 2) (.q [.n s.1, .q (s.2.map (partO E))]) = some (.q (s.2.map (partO E))) from rfl, Option.bind_some, this]
    rfl
  · exact ev_cond (ev_comp rfl (ev_pair rfl (ev_const rfl))) ((ev_comp rfl rfl).trans (by rw [lam_comp _ _ (.inr (catF_ne _))])) rfl

/-! ## What the constraints are told by -/

def askedOf (h : String) (r : JRule) : JRule := heldR { r with head := h }
def checkO (E : Setting) (h : String) (c : Check) : Obj :=
  .q [.a c.name, c.tell.lam, .q (c.rules.map fun r => joinO E (askedOf h r)), .q (c.covered.map fun r => joinO E (askedOf h r)), tv c.update]
def CheckOk (h : String) (c : Check) : Prop := (∀ r ∈ c.rules, Sized (askedOf h r)) ∧ ∀ r ∈ c.covered, Sized (askedOf h r)

/-- The function of a list that is the empty one where nothing is left, and of any other what f makes. -/
def bIfAny (f : Form) : Form := bCond (.const (Form.comp (.prim "null") (.prim "id")).lam) (.const (Form.const (.q [])).lam) f
def checkM : Form :=
  let held := fun i => Form.comp (bCat joinsF) (.sel i)
  let broken := Form.cond (.comp (.prim "null") (.sel 4)) (held 3) (bMinus (held 3) (held 4))
  let at' := fun i => bComp broken (.const (Form.pair (.sel 1) (.comp (.sel i) (.sel 2))).lam)
  bComp (bIfAny (bList (listF [bPair (bConst (.sel 1)) (.sel 2)])))
    (.cond (.sel 5) (.const (Form.comp (.prim "dedup") (.sel 1)).lam) (bComp (.const (Form.prim "dedup").lam) (bMinus (at' 2) (at' 1))))

theorem mk_check (E : Setting) (h : String) (c : Check) (ok : CheckOk h c) : Makes (checkO E h c) checkM (c.toldF E h) := by
  have rules : Makes (checkO E h c) (.comp (bCat joinsF) (.sel 3)) (Core.catF (c.rules.map fun r => Change.joinF E (askedOf h r))) :=
    .of rfl (mk_cat c.rules fun r hr => mk_join E _ (ok.1 r hr))
  have covered : Makes (checkO E h c) (.comp (bCat joinsF) (.sel 4)) (Core.catF (c.covered.map fun r => Change.joinF E (askedOf h r))) :=
    .of rfl (mk_cat c.covered fun r hr => mk_join E _ (ok.2 r hr))
  have none : evF (.comp (.prim "null") (.sel 4)) (checkO E h c) = some (tv c.covered.isEmpty) := by
    rw [evF_comp, show evF (.sel 4) (checkO E h c) = some (.q (c.covered.map fun r => joinO E (askedOf h r))) from rfl]
    cases c.covered <;> rfl
  have broken := Makes.when none (fun _ => rules) (fun _ => mk_minus rules covered)
  have plain : ∀ i, (∀ a b, Form.pair (.sel 1) (.comp (.sel i) (.sel 2)) ≠ .pair a b) ∨
      (if c.covered.isEmpty = true then Core.catF (c.rules.map fun r => Change.joinF E (askedOf h r)) else
        .comp diffF (.pair (Core.catF (c.rules.map fun r => Change.joinF E (askedOf h r))) (Core.catF (c.covered.map fun r => Change.joinF E (askedOf h r))))) ≠
        .prim "apndl" := fun i => .inr (by split; exact catF_ne _; simp)
  have two := fun i => Makes.comp broken (.lit (f := .pair (.sel 1) (.comp (.sel i) (.sel 2)))) (plain i)
  exact Makes.comp (.cond .lit .lit (.list (Makes.cons (.pair (.const rfl) (show Makes _ (.sel 2) c.tell from rfl)) Makes.nil)))
    (.when rfl (fun _ => .lit) fun _ => .comp .lit (mk_minus (two 2) (two 1))) (.inr fun h => nomatch h)

/-! ## What the mandatory constraints on one population owe -/

def owedO (o : Owed) : Obj :=
  .q [.q (o.roles.map fun (h, _, k, j) => .q [.a h, .a k, roleO k j, .n (j + 2)]), .q (o.players.map fun (f, p) => .q [.a f, roleO f p, .n (p + 2)])]
def owesM : Form := .comp (bCat (bComp (bMark (.sel 1)) (bLacks (.sel 2) (.sel 3) (.sel 4)))) (.sel 1)
def playsM : Form :=
  bMinus (.const (Form.sel 1).lam) (bMinus (.const (Form.sel 1).lam) (.comp (bCat (bComp (bAlpha (.sel 3)) (bAtRole (.sel 1) (.sel 2)))) (.sel 2)))

theorem mk_owes (o : Owed) : Makes (owedO o) owesM o.owesF :=
  .of rfl (mk_cat (g := fun (h, _, k, j) => .comp (.alpha (listF [.const (.a h), .prim "id"])) (lacksOf k j)) o.roles fun (h, _, k, j) _ =>
    .comp (mk_mark rfl) (mk_lacks rfl rfl rfl) (.inr (by simp)))
theorem mk_plays (o : Owed) : Makes (owedO o) playsM o.playsF :=
  mk_minus .lit (mk_minus .lit (.of rfl (mk_cat (g := fun x => .comp (.alpha (.sel (x.2 + 2))) (atF x.1 (some x.2))) o.players fun x _ =>
    .comp (.alpha (show Makes (.q [.a x.1, roleO x.1 x.2, .n (x.2 + 2)]) (.sel 3) (.sel (x.2 + 2)) from rfl)) (mk_atRole rfl rfl) (.inr (by simp)))))

def toldO (plays name k : String) (j : Nat) : Obj := .q [primO plays, .a name, .a k, roleO k j, .n (j + 2)]
def toldM : Form :=
  let now := bComp (.sel 1) (.const (Form.pair (.sel 1) (.sel 3)).lam)
  let before := bComp (bComp (.sel 1) (bPair (bLacks (.sel 3) (.sel 4) (.sel 5)) (.const (Form.sel 2).lam))) (.const (Form.pair (.sel 1) (.sel 2)).lam)
  bComp (bComp (bIfAny (bList (listF [bPair (bConst (.sel 2)) (.const (Form.prim "id").lam)]))) (bMinus now before))
    (.const (listF [Form.comp (.prim "dedup") (.comp (.alpha (.sel 2)) (.sel 1)), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)]).lam)

theorem mk_told (plays name k : String) (j : Nat) (h : plays ≠ "apndl") : Makes (toldO plays name k j) toldM (Owed.toldF plays name k j) :=
  have p : Makes (toldO plays name k j) (.sel 1) (.prim plays) := rfl
  .comp (.comp (.cond .lit .lit (.list (Makes.cons (.pair (.const rfl) .lit) Makes.nil)))
    (mk_minus (.comp p .lit (.inr (by simpa using h))) (.comp (.comp p (.pair (mk_lacks rfl rfl rfl) .lit) (.inr (by simpa using h))) .lit (.inr (by simp)))) (.inr fun h => nomatch h))
    .lit (.inr (by simp))

/-! ## The small ones of a fact type -/

def againM : Form := bCat partM
def allWhysM : Form := bComp (.const (Form.prim "dedup").lam) (bCat whysF)
def ownM : Form := .cond (.prim "null") (.const (Form.const (.q [])).lam)
  (bComp (bAlpha (bPair (bConst (.sel 1)) (.const (Form.prim "id").lam))) (.const (Form.sel 1).lam))
def subjectM : Form := bComp (.const (Form.prim "dedup").lam) (bCat (bComp (bAlpha (.prim "id")) (.const (Form.sel 1).lam)))
def heldO (k : String) (j : Nat) : Obj := .q [.a k, roleO k j, .n (j + 2)]
def heldM : Form :=
  bComp (bMinus (.const (Form.sel 1).lam) (.const diffF.lam)) (bPair (.const (Form.sel 1).lam) (bComp (bAtRole (.sel 1) (.sel 2)) (bPlayers (.sel 3))))

theorem mk_again (E : Setting) (ps : List Part) (h : ∀ p ∈ ps, PartOk p) :
    Makes (.q (ps.map (partO E))) againM (Core.catF (ps.map (·.form E))) := mk_cat ps fun p hp => mk_part E p (h p hp)
theorem mk_allWhys (E : Setting) (rs : List (JRule × String)) (h : ∀ r ∈ rs, Sized (heldR r.1)) :
    Makes (.q (rs.map fun (r, text) => whyO E text r)) allWhysM (.comp (.prim "dedup") (Core.catF (rs.map fun (r, text) => whyF E text r))) :=
  .comp .lit (mk_cat rs fun r hr => mk_why E r.2 r.1 (h r hr)) (.inr (by simp))
theorem mk_own (n : Option Nat) : Makes (.q (n.toList.map .n)) ownM
    (match n with | some n => .comp (.alpha (.pair (.const (.n n)) (.prim "id"))) (.sel 1) | none => .const (.q [])) := by
  cases n with
  | none => rfl
  | some n =>
    rw [Makes, ownM, evF_cond_F _ _ _ _ rfl]
    exact Makes.comp (.alpha (.pair (.const rfl) .lit)) .lit (.inr (by simp))
theorem mk_subject (is : List Nat) : Makes (nums (is.map (· + 1))) subjectM
    (.comp (.prim "dedup") (Core.catF (is.map fun i => .comp (.alpha (.sel (i + 1))) (.sel 1)))) := by
  refine .comp .lit ?_ (.inr (by simp))
  rw [nums, List.map_map]
  exact mk_cat is fun i _ => .comp (.alpha (f := .sel (i + 1)) (by rw [Makes, evF_prim, prim_id]; rfl)) .lit (.inr (by simp))
theorem mk_held (k : String) (j : Nat) : Makes (heldO k j) heldM
    (.comp (.comp diffF (.pair (.sel 1) diffF)) (.pair (.sel 1) (.comp (atF k (some j)) (playersOf j)))) :=
  .comp (mk_minus .lit .lit) (.pair .lit (.comp (mk_atRole rfl rfl) (mk_players rfl) (.inr (by simp [atF])))) (.inr (by simp))

end Core.Made
