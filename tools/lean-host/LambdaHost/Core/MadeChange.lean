import LambdaHost.Core.ChangeForms
import LambdaHost.Core.MadeJoin

/-! # What makes a join from facts it is given

A rule that a change is followed by is a join from facts: its first leg is one of the facts, and each leg after it is
read from the state, at a role whose value is known (Change.joinF). Its function is made from the rule as compileJR's is,
the legs by one function for every leg. -/
namespace Core.Made
open JoinForm Join Change

/-! ## The role that a leg is read at -/

/-- An argument of a leg with what reads the leg's facts by it: the name that answers the facts with a value at the
role, and whether the value names one fact. -/
def askedO (E : Setting) (ft : String) (x : Arg × Nat) : Obj :=
  .q [argO x.1, .a (Sql.roleName Sql.manyAt ft (x.2 + 1)), tv (E.single.contains (ft, x.2))]
/-- What the functions of a change know of a leg: how each argument is asked, the name that answers all facts of the
fact type, and the facts of a literal relation, which no store holds. -/
def knownO (E : Setting) (l : Leg) : List Obj :=
  [.q (l.args.zipIdx.map (askedO E l.ft)), .a ("read " ++ l.ft), match E.lits[l.ft]? with | some fs => .q [con (popObj fs)] | none => .q []]

def isBound (B : List Nat) (x : Arg × Nat) : Bool := match x.1 with | .var v => B.contains v | .val _ => false
def isSaid (x : Arg × Nat) : Bool := match x.1 with | .var _ => false | .val _ => true
/-- The arguments whose value is known: first those of a variable bound, then those that state one. -/
def knownArgs (B : List Nat) (l : Leg) : List (Arg × Nat) := l.args.zipIdx.filter (isBound B) ++ l.args.zipIdx.filter isSaid
/-- The one that the leg is read by: one whose value names one fact, or else the first. -/
def pickOf (E : Setting) (B : List Nat) (l : Leg) : Option (Arg × Nat) :=
  ((knownArgs B l).filter (fun x => E.single.contains (l.ft, x.2)) ++ knownArgs B l).head?

theorem filterMap_if {α β : Type} (p : α → Bool) (f : α → β) : ∀ xs : List α,
    (xs.filterMap fun x => if p x then some (f x) else none) = (xs.filter p).map f
  | [] => rfl
  | x :: xs => by
    have ih := filterMap_if p f xs
    cases h : p x <;> simp [h, ih]

theorem roleOf_pick (E : Setting) (B : List Nat) (l : Leg) : roleOf E B l = (pickOf E B l).map (·.2) := by
  have one : (l.args.zipIdx.filterMap fun (a, i) => match a with | .var v => if B.contains v then some i else none | _ => none) =
      (l.args.zipIdx.filter (isBound B)).map (·.2) := by
    rw [← filterMap_if]
    congr 1
    funext ⟨a, i⟩
    cases a <;> simp [isBound]
  have two : (l.args.zipIdx.filterMap fun (a, i) => match a with | .val _ => some i | _ => none) = (l.args.zipIdx.filter isSaid).map (·.2) := by
    rw [← filterMap_if]
    congr 1
    funext ⟨a, i⟩
    cases a <;> simp [isSaid]
  have key : ∀ xs ys : List Nat, xs = (l.args.zipIdx.filter (isBound B)).map (·.2) → ys = (l.args.zipIdx.filter isSaid).map (·.2) →
      (((xs ++ ys).find? fun j => E.single.contains (l.ft, j)).orElse fun _ => (xs ++ ys).head?) = (pickOf E B l).map (·.2) := by
    rintro _ _ rfl rfl
    rw [← List.map_append, show l.args.zipIdx.filter (isBound B) ++ l.args.zipIdx.filter isSaid = knownArgs B l from rfl, pickOf,
      List.head?_append, List.head?_filter, List.find?_map, List.head?_map]
    simp only [Function.comp_def]
    cases (knownArgs B l).find? (fun x => E.single.contains (l.ft, x.2)) <;> rfl
  exact key _ _ one two

theorem pick_mem {E : Setting} {B : List Nat} {l : Leg} {x : Arg × Nat} (h : pickOf E B l = some x) : l.args[x.2]? = some x.1 := by
  have m := List.mem_of_head? h
  have : x ∈ l.args.zipIdx := by
    simp only [knownArgs, List.mem_append, List.mem_filter] at m
    rcases m with ⟨m | m, _⟩ | m | m <;> exact m.1
  simpa using List.mem_zipIdx_iff_getElem?.mp this

theorem idxOf_of {v k : Nat} : ∀ B : List Nat, B.idxOf? v = some k → B.idxOf v = k
  | [], h => by simp at h
  | b :: B, h => by
    rw [List.idxOf?_cons] at h
    rw [List.idxOf_cons]
    cases e : b == v
    · rw [e] at h
      simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simp [idxOf_of B hj]
    · rw [e] at h; simpa using h

theorem bound_some (B : List Nat) (v : Nat) : (B.idxOf? v).isSome = B.contains v := by
  cases h : B.idxOf? v with
  | none => simpa using JoinForm.idxOf?_none h
  | some k => simpa using List.mem_of_getElem? (JoinForm.idxOf?_get h)

section
variable (E : Setting) (B : List Nat) (l : Leg)

/-- An argument as it is asked, with what reads it of a row, where it is known. -/
def knownArgO (x : Arg × Nat) : Obj := .q [askedO E l.ft x, found? (outF B x.1)]

/-- Over ⟨arguments as they are asked, variables with their columns⟩: the one that the leg is read by, in a sequence. -/
def pickF : Form :=
  let kind := Form.comp (.sel 1) (.comp (.sel 1) (.sel 1))
  let said := eqF kind (.const (.a "val"))
  let bound := Form.cond said (.const F) (.comp (.prim "not") (.comp (.prim "null") (.sel 2)))
  .comp (.cond (.prim "null") (.const (.q [])) (listF [.sel 1]))
    (.comp (.comp (.prim "concat") (.pair (.filter (.comp (.sel 3) (.sel 1))) (.prim "id")))
      (.comp (.comp (.prim "concat") (.pair (.filter bound) (.filter said)))
        (.comp (.alpha (.pair (.sel 1) (.comp readOut (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))) (.prim "distr"))))

theorem evF_pickF : evF pickF (.q [.q (l.args.zipIdx.map (askedO E l.ft)), .q (envO B (rowSrcs B.length))]) =
    some (match pickOf E B l with | some x => .q [knownArgO E B l x] | none => .q []) := by
  have said : ∀ x, evF (eqF (.comp (.sel 1) (.comp (.sel 1) (.sel 1))) (.const (.a "val"))) (knownArgO E B l x) = some (tv (isSaid x)) := by
    intro x; obtain ⟨a | c, i⟩ := x <;> rfl
  have bound : ∀ x, evF (.cond (eqF (.comp (.sel 1) (.comp (.sel 1) (.sel 1))) (.const (.a "val"))) (.const F)
      (.comp (.prim "not") (.comp (.prim "null") (.sel 2)))) (knownArgO E B l x) = some (tv (isBound B x)) := by
    intro x
    have s := said x
    obtain ⟨v | c, i⟩ := x
    · rw [evF_cond_F _ _ _ _ s]
      have b := bound_some B v
      simp only [isBound, ← b]
      cases h : B.idxOf? v <;> simp [evF_comp, evF_sel, evF_prim, prim_null, prim_not, knownArgO, outF, h, found?]
    · rw [evF_cond_T _ _ _ _ s]; rfl
  have single : ∀ x, evF (.comp (.sel 3) (.sel 1)) (knownArgO E B l x) = some (tv (E.single.contains (l.ft, x.2))) := fun _ => rfl
  have keep : ∀ (p : Form) (q : Arg × Nat → Bool), (∀ x, evF p (knownArgO E B l x) = some (tv (q x))) → ∀ xs : List (Arg × Nat),
      evF (.filter p) (.q (xs.map (knownArgO E B l))) = some (.q ((xs.filter q).map (knownArgO E B l))) := by
    intro p q h xs
    rw [evF_filter _ _ (by intro y hy; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; rw [h]; rfl), List.filter_map]
    congr 3
    exact List.filter_congr fun x _ => by rw [Function.comp, h, holds_tv]
  have with' : evF (.comp (.alpha (.pair (.sel 1) (.comp readOut (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))) (.prim "distr"))
      (.q [.q (l.args.zipIdx.map (askedO E l.ft)), .q (envO B (rowSrcs B.length))]) = some (.q (l.args.zipIdx.map (knownArgO E B l))) := by
    have d : evF (.prim "distr") (.q [.q (l.args.zipIdx.map (askedO E l.ft)), .q (envO B (rowSrcs B.length))]) =
        some (.q (l.args.zipIdx.map fun x => .q [askedO E l.ft x, .q (envO B (rowSrcs B.length))])) := by
      rw [evF_prim, prim_distr, List.map_map]; rfl
    rw [evF_comp, d, Option.bind_some]
    refine evF_each _ fun x _ => ?_
    have r := evF_readOut B x.1
    simp [evF_pair, evF_sel, evF_comp, askedO, r, knownArgO]
  rw [pickF, evF_comp, evF_comp, evF_comp, with', Option.bind_some, evF_comp, evF_pair, keep _ _ bound, keep _ _ said]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  rw [← List.map_append, ← knownArgs, evF_comp, evF_pair, keep _ _ single, evF_prim, prim_id]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  rw [← List.map_append, pickOf]
  generalize (knownArgs B l).filter _ ++ knownArgs B l = xs
  cases xs with
  | nil => rfl
  | cons x xs => simp [evF_prim, prim_null, evF_listF, evF_sel, tv, F, evF_cond_def]

/-! ## The facts that a leg reads -/

/-- Over the argument that a leg is read by: the function that answers its values, over the rows. -/
def bValues : Form :=
  .cond (eqF (.comp (.sel 1) (.comp (.sel 1) (.sel 1))) (.const (.a "val")))
    (.pair (.const (.a "CONST")) (.comp (.prim "tl") (.comp (.sel 2) (.comp (.sel 1) (.sel 1)))))
    (bComp (.const (Form.prim "dedup").lam) (bComp (bAlpha (.comp (.sel 1) (.sel 2))) (.const (Form.prim "id").lam)))

variable {E B l}

theorem mk_values {x : Arg × Nat} (h : pickOf E B l = some x) : Makes (knownArgO E B l x) bValues (valuesF B l (some x.2)) := by
  have a := pick_mem h
  obtain ⟨v | c, i⟩ := x
  · simp only at a
    have b : B.contains v = true := by
      have m := List.mem_of_head? h
      simp only [knownArgs, List.mem_append, List.mem_filter] at m
      rcases m with ⟨m | m, _⟩ | m | m <;> first | exact m.2 | exact absurd m.2 (by simp [isSaid])
    rw [← bound_some] at b
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp b
    have hi : B.idxOf v = k := idxOf_of B hk
    have read : Makes (knownArgO E B l (.var v, i)) (.comp (.sel 1) (.sel 2)) (.sel (B.idxOf v + 1)) := by
      rw [hi, Makes]; simp [knownArgO, outF, hk, found?, evF_comp, evF_sel]
    have : Makes (knownArgO E B l (.var v, i)) bValues (.comp (.prim "dedup") (.comp (.alpha (.sel (B.idxOf v + 1))) (.prim "id"))) := by
      rw [Makes, bValues, evF_cond_F _ _ _ _ rfl]
      exact Makes.comp .lit (.comp (.alpha read) .lit)
    have e : valuesF B l (some i) = .comp (.prim "dedup") (.comp (.alpha (.sel (B.idxOf v + 1))) (.prim "id")) := by
      unfold valuesF
      rw [show (some i).bind (l.args[·]?) = some (.var v) from a]
      rfl
    rw [e]; exact this
  · simp only at a
    have : Makes (knownArgO E B l (.val c, i)) bValues (.const (.q [.a c])) := rfl
    have e : valuesF B l (some i) = .const (.q [.a c]) := by
      unfold valuesF
      rw [show (some i).bind (l.args[·]?) = some (.val c) from a]
    rw [e]; exact this

/-- Over ⟨fact type, the argument that it is read by, the name that answers all its facts⟩: the function that reads its
facts from the state, over the values. -/
def bAt : Form :=
  let ft := Form.sel 1
  let pick := Form.sel 2
  let db := Form.comp (.sel 1) (.sel 2)
  let whole := bComp (.const (Form.alpha (.prim "apndl")).lam) (bComp (.const (Form.prim "distl").lam) (bPair (bConst ft)
    (bComp (.const (Form.prim "sqlite:query").lam) (bList (listF [.const db.lam, .sel 3, .const (Form.const (.q [])).lam])))))
  let asked := bComp (.const (Form.prim "change:ask").lam)
    (bList (listF [.const (Form.sel 1).lam, .const db.lam, bConst ft, .comp (.sel 2) (.comp (.sel 1) (.comp (.sel 1) pick))]))
  bComp (.const (Form.prim "change:held").lam) (bList (listF [.const (Form.sel 2).lam, bConst ft, .cond (.comp (.prim "null") pick) whole asked]))

/-- What a leg is read by, as an object. -/
def pickO (E : Setting) (B : List Nat) (l : Leg) : Obj := match pickOf E B l with | some x => .q [knownArgO E B l x] | none => .q []

theorem mk_at : Makes (.q [.a l.ft, pickO E B l, .a ("read " ++ l.ft)]) bAt (atF l.ft (roleOf E B l)) := by
  rw [roleOf_pick]
  unfold atF pickO
  refine .comp .lit (Makes.list (Makes.cons .lit (Makes.cons (Makes.const rfl) (Makes.cons ?_ Makes.nil))))
  cases pickOf E B l with
  | none =>
    rw [Makes, evF_cond_T _ _ _ _ rfl]
    exact Makes.comp .lit (.comp .lit (.pair (Makes.const rfl) (.comp .lit (Makes.list (Makes.cons .lit (Makes.cons rfl (Makes.cons .lit Makes.nil)))))))
  | some x =>
    rw [Makes, evF_cond_F _ _ _ _ rfl]
    exact Makes.comp .lit (Makes.list (Makes.cons .lit (Makes.cons .lit (Makes.cons (Makes.const rfl) (Makes.cons rfl Makes.nil)))))

/-- Over ⟨leg, its plan, the variables bound, …⟩: the function that leaves the rows after it, over ⟨rows, state⟩. -/
def bLegAt : Form :=
  let env := Form.comp rowEnvF (.sel 3)
  let known := fun (k : Nat) => Form.comp (.sel k) (.sel 1)
  let pick := Form.comp pickF (.pair (known 4) env)
  let values := Form.cond (.comp (.prim "null") pick) (.const (Form.const (.q [])).lam) (.comp bValues (.comp (.sel 1) pick))
  let facts := Form.cond (.comp (.prim "null") (known 6))
    (bComp (.comp bAt (listF [known 1, pick, known 5])) (bPair (bComp values (.const (Form.sel 1).lam)) (.const (Form.sel 2).lam)))
    (.comp (.sel 1) (known 6))
  bPair (bComp (.const (Form.sel 1).lam) (bComp bLeg (bPair (.const (Form.sel 1).lam) facts))) (.const (Form.sel 2).lam)

theorem mk_legAt (E : Setting) (l : Leg) (B : List Nat) (fs : List Obj) (hB : B.length < 2 ^ 62) :
    Makes (.q (legO l (knownO E l) :: planO B (rowSrcs B.length) l.args :: [.q (varsO B), .q fs])) bLegAt (legAtF E B l) := by
  let X : Obj := .q (legO l (knownO E l) :: planO B (rowSrcs B.length) l.args :: [.q (varsO B), .q fs])
  have env : evF (.comp rowEnvF (.sel 3)) X = some (.q (envO B (rowSrcs B.length))) := by
    rw [evF_comp, show evF (.sel 3) X = some (.q (varsO B)) from rfl, Option.bind_some, evF_rowEnvF B hB]
  have pick : evF (.comp pickF (.pair (.comp (.sel 4) (.sel 1)) (.comp rowEnvF (.sel 3)))) X = some (pickO E B l) := by
    rw [evF_comp, evF_pair, env, show evF (.comp (.sel 4) (.sel 1)) X = some (.q (l.args.zipIdx.map (askedO E l.ft))) from rfl]
    exact evF_pickF E B l
  have leg := mk_leg l (knownO E l) B [.q (varsO B), .q fs]
  have side : ∀ rd, legForm B l rd ≠ .prim "apndl" := by intro rd; simp [legForm]
  unfold legAtF
  refine .pair (.comp .lit (.comp leg (.pair .lit ?_) (.inr (side _)))) .lit
  show Makes X _ _
  cases lits : E.lits[l.ft]? with
  | some fs' =>
    have : evF (.comp (.sel 6) (.sel 1)) X = some (.q [con (popObj fs')]) := by
      show some (match E.lits[l.ft]? with | some fs => Obj.q [con (popObj fs)] | none => .q []) = _
      rw [lits]
    rw [Makes, evF_cond_F _ _ _ _ (by rw [evF_comp, this]; rfl), evF_comp, this]
    rfl
  | none =>
    have : evF (.comp (.sel 6) (.sel 1)) X = some (.q []) := by
      show some (match E.lits[l.ft]? with | some fs => Obj.q [con (popObj fs)] | none => .q []) = _
      rw [lits]
    rw [Makes, evF_cond_T _ _ _ _ (by rw [evF_comp, this]; rfl)]
    have at' : Makes X (.comp bAt (listF [.comp (.sel 1) (.sel 1), .comp pickF (.pair (.comp (.sel 4) (.sel 1)) (.comp rowEnvF (.sel 3))), .comp (.sel 5) (.sel 1)]))
        (atF l.ft (roleOf E B l)) := by
      refine .of (y := .q [.a l.ft, pickO E B l, .a ("read " ++ l.ft)]) ?_ mk_at
      simp only [evF_listF, List.mapM_cons, List.mapM_nil, pick]
      rfl
    refine Makes.comp at' (.pair (.comp ?_ .lit) .lit) (.inr (by simp [atF]))
    show Makes X _ _
    rw [roleOf_pick]
    cases p : pickOf E B l with
    | none =>
      rw [Makes, evF_cond_T _ _ _ _ (by rw [evF_comp, pick, pickO, p]; rfl)]; rfl
    | some x =>
      rw [Makes, evF_cond_F _ _ _ _ (by rw [evF_comp, pick, pickO, p]; rfl)]
      refine Makes.of (y := knownArgO E B l x) ?_ (mk_values p)
      rw [evF_comp, pick, pickO, p]; rfl

end

/-! ## The legs after the first, and the join -/

/-- Over the functions of legs: leg after leg, while a row is left. -/
def bWhile : Form :=
  .comp (.insert (bCond (.const (Form.comp (.prim "null") (.sel 1)).lam) (.const (Form.prim "id").lam) (bComp (.sel 2) (.sel 1))))
    (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [(Form.prim "id").lam]))))

theorem mk_legsAt (E : Setting) (ls : List Leg) (B : List Nat) :
    Makes (.q ((legForms (legAtF E) B ls).map Form.lam)) bWhile (legsAtF E B ls) := by
  have run : ∀ (ls : List Leg) (B : List Nat), insO (evF (bCond (.const (Form.comp (.prim "null") (.sel 1)).lam) (.const (Form.prim "id").lam)
      (bComp (.sel 2) (.sel 1)))) ((legForms (legAtF E) B ls).map Form.lam ++ [(Form.prim "id").lam]) = some (legsAtF E B ls).lam := by
    intro ls
    induction ls with
    | nil => intro B; rfl
    | cons l ls ih =>
      intro B
      have plain : legsAtF E (nextB B l) ls ≠ .prim "apndl" := by cases ls <;> simp [legsAtF]
      rw [legForms, List.map_cons, List.cons_append, insO_end, ih (nextB B l), Option.bind_some, legsAtF,
        show ∀ p f g : Form, (Form.cond p f g).lam = ite' p.lam f.lam g.lam from fun _ _ _ => rfl, lam_comp _ _ (.inr plain)]
      exact ev_cond rfl rfl (ev_comp rfl rfl)
  rw [Makes, bWhile, evF_comp, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
  simp only [Option.bind_some, evF_prim, prim_concat2]
  exact run ls B

def joinO (E : Setting) (q : JRule) : Obj :=
  .q (.a q.head :: .q (q.out.map argO) :: [.q (q.legs.map fun l => legO l (knownO E l)), .q (q.cmps.map cmpO)])

/-- Over a rule whose first leg is one of the facts given: what a conclusion is made over (outO), and after it the first
leg with its plan. First what the first leg plans, ⟨rule, ⟨leg, its plan, no variables⟩⟩, then the legs after it. -/
def boundF : Form :=
  let start := Form.pair (.prim "id") (.comp (listF [.sel 1, planOf, .sel 2]) (.pair (.comp (.sel 1) (.sel 3)) (.const (.q []))))
  let after := Form.comp (chainF bLegAt) (.pair (.comp (.prim "tl") (.comp (.sel 3) (.sel 1))) (.comp nextVars (.sel 2)))
  .comp (.comp (listF [.comp (.sel 1) (.sel 1), .pair (.comp rowEnvF (.comp (.sel 1) (.sel 2))) (.comp (.sel 2) (.sel 2)), .comp (.sel 2) (.sel 1)])
    (.pair (.prim "id") after)) start

/-- The function of the rows that the legs leave, over ⟨facts, state⟩. -/
def bRowsFrom : Form :=
  let first := bComp (.const (Form.sel 1).lam) (bComp (.comp bLeg (.sel 3)) (.const (Form.pair (.const (.q [.q []])) (.sel 1)).lam))
  bComp (.const (Form.sel 1).lam) (bComp (.comp bWhile (.comp (.sel 2) (.sel 2))) (bPair first (.const (Form.sel 2).lam)))
def rowsFromF (E : Setting) (l : Leg) (ls : List Leg) : Form :=
  .comp (.sel 1) (.comp (legsAtF E (nextB [] l) ls) (.pair (.comp (.sel 1) (.comp (legForm [] l) (.pair (.const (.q [.q []])) (.sel 1)))) (.sel 2)))

/-- Over a rule whose first leg is one of the facts given: the function that answers what it concludes, over ⟨facts,
state⟩. -/
def joinsF : Form :=
  .cond (.comp (.prim "null") (.sel 3)) (.const (con (.q [])))
    (.comp (.cond allOutF (bComp bOutRows bRowsFrom) (.const (con (.q [])))) boundF)

section
variable (E : Setting) (q : JRule)

theorem evF_legs_null (h : q.legs = []) : evF (.comp (.prim "null") (.sel 3)) (joinO E q) = some T := by
  rw [evF_comp, show evF (.sel 3) (joinO E q) = some (.q (q.legs.map fun l => legO l (knownO E l))) from rfl, h]; rfl

variable {q} {l : Leg} {ls : List Leg}
variable (hq : q.legs = l :: ls)
include hq

theorem evF_third : evF (.sel 3) (joinO E q) = some (.q (legO l (knownO E l) :: ls.map fun l => legO l (knownO E l))) := by
  rw [show evF (.sel 3) (joinO E q) = some (.q (q.legs.map fun l => legO l (knownO E l))) from rfl, hq]; rfl

theorem evF_legs_some : evF (.comp (.prim "null") (.sel 3)) (joinO E q) = some F := by rw [evF_comp, evF_third E hq]; rfl

/-- The first leg with its plan. -/
def firstO (E : Setting) (l : Leg) : Obj := .q (legO l (knownO E l) :: planO [] (rowSrcs 0) l.args :: [.q (varsO [])])
/-- What the conclusions of a join from facts are made over. -/
def fromO (E : Setting) (q : JRule) (l : Leg) (ls : List Leg) : Obj :=
  outO (legsB (nextB [] l) ls) q (.q (q.legs.map fun l => legO l (knownO E l)))
    (.q ((legForms (legAtF E) (nextB [] l) ls).map Form.lam)) [firstO E l]

theorem evF_boundF (h : (q.legs.flatMap (·.args)).length < 2 ^ 62) : evF boundF (joinO E q) = some (fromO E q l ls) := by
  have third := evF_third E hq
  rw [hq, List.flatMap_cons, List.length_append] at h
  have plan := evF_planOf l (knownO E l) [] (by decide) (by omega)
  have start : evF (.pair (.prim "id") (.comp (listF [.sel 1, planOf, .sel 2]) (.pair (.comp (.sel 1) (.sel 3)) (.const (.q [])))))
      (joinO E q) = some (.q [joinO E q, firstO E l]) := by
    have : evF (.pair (.comp (.sel 1) (.sel 3)) (.const (.q []))) (joinO E q) = some (.q [legO l (knownO E l), .q (varsO [])]) := by
      rw [evF_pair, evF_comp, third]; rfl
    have three : evF (listF [.sel 1, planOf, .sel 2]) (.q [legO l (knownO E l), .q (varsO [])]) = some (firstO E l) := by
      rw [evF_listF]; simp only [List.mapM_cons, List.mapM_nil, plan]; rfl
    rw [evF_pair, evF_prim, prim_id, evF_comp, this, Option.bind_some, Option.bind_some, three]; rfl
  have vars : evF (.comp nextVars (.sel 2)) (.q [joinO E q, firstO E l]) = some (.q (varsO (nextB [] l))) := by
    have := evF_nextVars l (knownO E l) [] []
    rw [evF_comp]; exact this
  have grow := nextB_grow [] l
  have after : evF (.comp (chainF bLegAt) (.pair (.comp (.prim "tl") (.comp (.sel 3) (.sel 1))) (.comp nextVars (.sel 2)))) (.q [joinO E q, firstO E l]) =
      some (chainO (legsB (nextB [] l) ls, legForms (legAtF E) (nextB [] l) ls)) := by
    have c := evF_chainF (what := legAtF E) (one := bLegAt) (known := knownO E) (fun l B fs hB => mk_legAt E l B fs hB) ls (nextB [] l)
      (by simp only [List.length_nil] at grow; omega)
    have t3 : evF (.comp (.prim "tl") (.comp (.sel 3) (.sel 1))) (.q [joinO E q, firstO E l]) = some (.q (ls.map fun l => legO l (knownO E l))) := by
      rw [evF_comp, evF_comp, show evF (.sel 1) (.q [joinO E q, firstO E l]) = some (joinO E q) from rfl, Option.bind_some, third]; rfl
    rw [evF_comp, evF_pair, t3, vars]; exact c
  have hB : (legsB (nextB [] l) ls).length < 2 ^ 62 := by
    have := legsB_grow ls (nextB [] l); simp only [List.length_nil] at grow; omega
  have env := evF_rowEnvF _ hB
  rw [boundF, evF_comp, start, Option.bind_some, evF_comp, evF_pair, evF_prim, prim_id, after]
  simp [evF_listF, evF_comp, evF_pair, evF_sel, chainO, env, outO, joinO, fromO]

omit hq in
theorem legsAtF_plain (B : List Nat) : ∀ ls : List Leg, legsAtF E B ls ≠ .prim "apndl" := by intro ls; cases ls <;> simp [legsAtF]

omit hq in
theorem mk_rowsFrom (q : JRule) (l : Leg) (ls : List Leg) : Makes (fromO E q l ls) bRowsFrom (rowsFromF E l ls) :=
  have first : Makes (fromO E q l ls) (.comp bLeg (.sel 3)) (legForm [] l) :=
    .of (y := firstO E l) rfl (mk_leg l (knownO E l) [] [.q (varsO [])])
  .comp .lit (.comp (.of rfl (mk_legsAt E ls _)) (.pair (.comp .lit (.comp first .lit (.inr (by simp [legForm])))) .lit)
    (.inr (legsAtF_plain E _ ls))) (.inr (by simp))
end

/-- **A join from facts is made from its rule, by one function for all rules.** -/
theorem mk_join (E : Setting) (q : JRule) (h : (q.legs.flatMap (·.args)).length < 2 ^ 62) :
    Makes (joinO E q) joinsF (Change.joinF E q) := by
  cases hq : q.legs with
  | nil =>
    have e : Change.joinF E q = .const (.q []) := by unfold Change.joinF; rw [hq]; rfl
    rw [e, Makes, joinsF, evF_cond_T _ _ _ _ (evF_legs_null E q hq)]; rfl
  | cons l ls =>
    have e : Change.joinF E q = (match q.out.mapM (outF (legsB (nextB [] l) ls)) with
        | none => .const (.q [])
        | some fs => .comp (outRowsF q fs (legsB (nextB [] l) ls)) (rowsFromF E l ls)) := by
      unfold Change.joinF; rw [hq]; rfl
    rw [e, Makes, joinsF, evF_cond_F _ _ _ _ (evF_legs_some E hq)]
    refine Makes.of (evF_boundF E hq h) ?_
    refine (mk_allOut (f := fun fs => .comp (outRowsF q fs (legsB (nextB [] l) ls)) (rowsFromF E l ls)) (g := .const (.q []))
      (.comp (.comp (.alpha mk_row) mk_passes (.inr (by simp))) (mk_rowsFrom E q l ls) (.inr (by simp [outRowsF])))
      (show Makes _ (.const (con (.q []))) (.const (.q [])) from rfl)).trans ?_
    cases q.out.mapM (outF (legsB (nextB [] l) ls)) <;> rfl

end Core.Made
