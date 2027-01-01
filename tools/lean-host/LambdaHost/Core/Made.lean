import LambdaHost.Core.Share
import LambdaHost.Core.Delta

/-! # Forms made from objects

A kind of constraint or rule is one definition for every object of that kind (Definition "The metamodel", equation K): from
the object it makes the function that does the object's work, and applies that. So the definition works on functions as
objects: a composition is the sequence COMP, f, g, and a form that makes one is a construction of a constant and two forms.

`Form.lam` is the object of a form, with its constructions flat, as a program holds them. What follows are the forms
that make such objects from others, each with what it answers. -/
namespace Core.Made
open Mu Algebra

/-! ## Functions as objects -/

def cmp (f g : Obj) : Obj := .q [.a "COMP", f, g]
def con (c : Obj) : Obj := .q [.a "CONST", c]
def alp (f : Obj) : Obj := .q [.a "ALPHA", f]
def ite' (p f g : Obj) : Obj := .q [.a "COND", p, f, g]
/-- The functions of a construction, which of none is the constant empty sequence. -/
def lst : List Obj → Obj
  | [] => con (.q [])
  | fs => .q (.a "CONS" :: fs)
def fil (p : Obj) : Obj := cmp (.a "theta:flatten") (alp (ite' p (lst [.a "id"]) (con (.q []))))

/-- A primitive as a program names it: its lambda name, or for value:text_add the composition it stands for (primV). -/
def primO : String → Obj
  | "concat" => .a "theta:flatten"
  | "member" => .a "theta:member"
  | "dedup" => .a "theta:dedup"
  | "value:text_add" => .q [.a "COMP", .a "value:text", .a "value:add"]
  | p => .a p

/-- On ⟨i, x⟩, a function applied n times to x, i counted from 0 (Form.toV). -/
def iterO (n : Nat) (f : Obj) : Obj :=
  cmp (.n 2) (cmp (.q [.a "WHILE", cmp (.a "gt") (lst [con (.n n), .n 1]),
    lst [cmp (.a "+") (lst [.n 1, con (.n 1)]), cmp f (.n 2)]]) (lst [con (.n 0), .a "id"]))
def iterAllO : Nat → Obj → Obj
  | 0, _ => .a "id"
  | n + 1, f => cmp (iterAllO n f) f

/-- The functions that an object constructs, where it is a construction. -/
def fnsOf : Obj → Option (List Obj)
  | .q (.a "CONS" :: fs) => some fs
  | .q [.a "CONST", .q []] => some []
  | _ => none

theorem fnsOf_lst : ∀ fs, fnsOf (lst fs) = some fs
  | [] => rfl
  | _ :: _ => rfl

end Core.Made

namespace Core
open Made

/-- A form as the object a program holds: an apndl of a function and a construction is the construction with the function
first, so a list of functions is one construction. -/
def Form.lam : Form → Obj
  | .prim p => primO p
  | .sel k => .n k
  | .const c => con c
  | .comp f g => match f, g with
    | .prim "apndl", .pair a b => match fnsOf b.lam with
      | some fs => lst (a.lam :: fs)
      | none => cmp (.a "apndl") (lst [a.lam, b.lam])
    | f, g => cmp f.lam g.lam
  | .pair f g => lst [f.lam, g.lam]
  | .alpha f => alp f.lam
  | .filter p => fil p.lam
  | .cond p f g => ite' p.lam f.lam g.lam
  | .iter n f => if n < 2 ^ 63 then iterO n f.lam else iterAllO n f.lam
  | .insert f => .q [.a "INSERT", f.lam]

namespace Made

theorem lam_listF : ∀ fs : List Form, (listF fs).lam = lst (fs.map Form.lam)
  | [] => rfl
  | f :: fs => by rw [listF, Form.lam, lam_listF fs, fnsOf_lst]; rfl

theorem lam_apndl (a : Form) (fs : List Form) :
    (Form.comp (.prim "apndl") (.pair a (listF fs))).lam = lst (a.lam :: fs.map Form.lam) := lam_listF (a :: fs)

/-- A composition is one of its two functions, where the second is no construction or the first is not apndl. -/
theorem lam_comp (f g : Form) (h : (∀ a b, g ≠ .pair a b) ∨ f ≠ .prim "apndl") : (Form.comp f g).lam = cmp f.lam g.lam := by
  rw [Form.lam]
  intro a b hf hg
  rcases h with h | h
  · exact absurd hg (h a b)
  · exact absurd hf h

/-! ## Forms that make them

Each is written b and the name of what it makes. -/

def bComp (f g : Form) : Form := listF [.const (.a "COMP"), f, g]
def bConst (f : Form) : Form := listF [.const (.a "CONST"), f]
def bAlpha (f : Form) : Form := listF [.const (.a "ALPHA"), f]
def bCond (p f g : Form) : Form := listF [.const (.a "COND"), p, f, g]
def bPair (f g : Form) : Form := listF [.const (.a "CONS"), f, g]
def bFilter (p : Form) : Form :=
  bComp (.const (.a "theta:flatten")) (bAlpha (bCond p (.const (lst [.a "id"])) (.const (con (.q [])))))
/-- The construction of the functions that a form answers. -/
def bList (fs : Form) : Form :=
  .comp (.cond (.prim "null") (.const (con (.q []))) (.comp (.prim "apndl") (.pair (.const (.a "CONS")) (.prim "id")))) fs

section
variable {f g p : Form} {x u v w : Obj}

theorem ev_comp (hf : evF f x = some u) (hg : evF g x = some v) : evF (bComp f g) x = some (cmp u v) := by
  simp [bComp, evF_listF, evF_const, hf, hg, cmp]
theorem ev_const (hf : evF f x = some u) : evF (bConst f) x = some (con u) := by
  simp [bConst, evF_listF, evF_const, hf, con]
theorem ev_alpha (hf : evF f x = some u) : evF (bAlpha f) x = some (alp u) := by
  simp [bAlpha, evF_listF, evF_const, hf, alp]
theorem ev_cond (hp : evF p x = some w) (hf : evF f x = some u) (hg : evF g x = some v) :
    evF (bCond p f g) x = some (ite' w u v) := by
  simp [bCond, evF_listF, evF_const, hp, hf, hg, ite']
theorem ev_pair (hf : evF f x = some u) (hg : evF g x = some v) : evF (bPair f g) x = some (lst [u, v]) := by
  simp [bPair, evF_listF, evF_const, hf, hg, lst]
theorem ev_filter (hp : evF p x = some w) : evF (bFilter p) x = some (fil w) :=
  ev_comp rfl (ev_alpha (ev_cond hp rfl rfl))
theorem ev_list {fs : List Obj} (hf : evF f x = some (.q fs)) : evF (bList f) x = some (lst fs) := by
  rw [bList, evF_comp, hf, Option.bind_some]
  cases fs with
  | nil => rfl
  | cons a as => rfl
end

/-! ## What makes what

A form b makes the form f of an object x where it answers f's object. Each way to put forms together has one that puts
together what makes them, so what makes a form is written as the form is, with a b before each name. -/

def Makes (x : Obj) (b f : Form) : Prop := evF b x = some f.lam

namespace Makes
variable {x : Obj} {a b c f g h : Form}

theorem lit : Makes x (.const f.lam) f := rfl
theorem comp (hf : Makes x a f) (hg : Makes x b g)
    (h : (∀ a b, g ≠ .pair a b) ∨ f ≠ .prim "apndl" := by first | (left; simp; done) | (right; simp; done)) :
    Makes x (bComp a b) (.comp f g) := (ev_comp hf hg).trans (by rw [lam_comp f g h])
theorem pair (hf : Makes x a f) (hg : Makes x b g) : Makes x (bPair a b) (.pair f g) := ev_pair hf hg
theorem alpha (hf : Makes x a f) : Makes x (bAlpha a) (.alpha f) := ev_alpha hf
theorem filter (hf : Makes x a f) : Makes x (bFilter a) (.filter f) := ev_filter hf
theorem cond (hf : Makes x a f) (hg : Makes x b g) (hh : Makes x c h) : Makes x (bCond a b c) (.cond f g h) := ev_cond hf hg hh
theorem const {u : Obj} (hu : evF a x = some u) : Makes x (bConst a) (.const u) := ev_const hu
/-- One of two, by what the maker asks of x. -/
theorem when {q : Bool} (hc : evF c x = some (tv q)) (hf : q = true → Makes x a f) (hg : q = false → Makes x b g) :
    Makes x (.cond c a b) (if q then f else g) := by
  cases q
  · exact (evF_cond_F _ _ _ _ hc).trans (hg rfl)
  · exact (evF_cond_T _ _ _ _ hc).trans (hf rfl)
/-- What a maker makes of an object that a form answers. -/
theorem of {y : Obj} {s : Form} (hs : evF s x = some y) (h : Makes y b f) : Makes x (.comp b s) f := by
  rw [Makes, evF_comp, hs, Option.bind_some]; exact h
theorem nil : evF (listF []) x = some (.q (([] : List Form).map Form.lam)) := rfl
theorem cons {bs fs : List Form} (hf : Makes x a f) (h : evF (listF bs) x = some (.q (fs.map Form.lam))) :
    evF (listF (a :: bs)) x = some (.q ((f :: fs).map Form.lam)) := by
  rw [Makes] at hf
  rw [listF, evF_comp, evF_pair, hf, h]; rfl
/-- The construction of several functions, by what makes each. -/
theorem list {s : Form} {fs : List Form} (h : evF s x = some (.q (fs.map Form.lam))) : Makes x (bList s) (listF fs) :=
  (ev_list h).trans (by rw [lam_listF])
end Makes

/-- A form asked of each of a sequence, by what it answers of each. -/
theorem evF_each {α : Type} {f : Form} {e g : α → Obj} (xs : List α) (h : ∀ a ∈ xs, evF f (e a) = some (g a)) :
    evF (.alpha f) (.q (xs.map e)) = some (.q (xs.map g)) := by
  have : (xs.map e).mapM (evF f) = some (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, List.mapM_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]; rfl
  rw [evF_alpha, this, Option.map_some]

/-! ## Numbering and folding -/

/-- A sequence turned. -/
def revF : Form :=
  .comp (.insert (.comp (.prim "concat") (.pair (.sel 2) (.sel 1))))
    (.comp (.prim "concat") (.pair (.alpha (listF [.prim "id"])) (.const (.q [.q []]))))

theorem insO_end {g : Obj → Option Obj} (x z : Obj) : ∀ ys : List Obj,
    insO g (x :: (ys ++ [z])) = (insO g (ys ++ [z])).bind fun acc => g (.q [x, acc])
  | [] => rfl
  | _ :: _ => rfl

theorem foldr_snoc {α : Type} : ∀ xs ys : List α, xs.foldr (fun a s => s ++ [a]) ys = ys ++ xs.reverse
  | [], _ => by simp
  | x :: xs, ys => by simp [foldr_snoc xs ys]

theorem evF_revF (xs : List Obj) : evF revF (.q xs) = some (.q xs.reverse) := by
  have one : (xs.mapM fun x => evF (listF [.prim "id"]) x) = some (xs.map fun x => .q [x]) :=
    mapM_some _ _ _ fun x _ => by simp [evF_listF, evF_prim, prim_id]
  rw [revF, evF_comp, evF_comp, evF_pair, evF_alpha, one]
  simp only [Option.map_some, Option.bind_some, evF_const, evF_prim, prim_concat2]
  have run : ∀ ys : List Obj, insO (evF (.comp (.prim "concat") (.pair (.sel 2) (.sel 1)))) (ys.map (fun x => .q [x]) ++ [.q []]) =
      some (.q (ys.foldr (fun a s => s ++ [a]) [])) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons, List.cons_append, insO_end, ih, Option.bind_some]
      simp [evF_comp, evF_pair, evF_sel, evF_prim, prim_concat2]
  show insO _ _ = _
  rw [run, foldr_snoc, List.nil_append]

/-- A fold from the left, over ⟨what is to be folded, the state to begin with⟩, by a step on ⟨the next, the state⟩. An
insert takes its sequence from the right, so the sequence is turned first. -/
def foldF (step : Form) : Form :=
  .comp (.insert step) (.comp (.prim "concat") (.pair (.comp revF (.sel 1)) (listF [.sel 2])))

theorem evF_foldF_eq (step : Form) (xs : List Obj) (z : Obj) :
    evF (foldF step) (.q [.q xs, z]) = insO (evF step) (xs.reverse ++ [z]) := by
  rw [foldF, evF_comp, evF_comp, evF_pair, evF_comp]
  simp [evF_sel, evF_revF, evF_listF, evF_prim, prim_concat2]
  rfl

/-- A fold answers the state after all, where at each place the step takes the state before it to the one after. -/
theorem evF_foldF {σ α : Type} {step : Form} {ea : α → Obj} {es : σ → Obj} {st : σ → α → σ} (xs : List α) (z : σ)
    (hg : ∀ pre a post, xs = pre ++ a :: post →
      evF step (.q [ea a, es (pre.foldl st z)]) = some (es (st (pre.foldl st z) a))) :
    evF (foldF step) (.q [.q (xs.map ea), es z]) = some (es (xs.foldl st z)) := by
  have run : ∀ n pre post, pre.length = n → xs = pre ++ post →
      insO (evF step) ((pre.map ea).reverse ++ [es z]) = some (es (pre.foldl st z)) := by
    intro n
    induction n with
    | zero => intro pre post hn _; rw [List.length_eq_zero_iff.mp hn]; rfl
    | succ n ih =>
      intro pre post hn h
      obtain ⟨p, a, rfl⟩ : ∃ p a, pre = p ++ [a] :=
        ⟨pre.dropLast, pre.getLast (by intro e; simp [e] at hn), (List.dropLast_concat_getLast _).symm⟩
      have h' : xs = p ++ a :: post := by rw [h, List.append_assoc]; rfl
      rw [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.cons_append, insO_end, ih p (a :: post) (by simpa using hn) h', Option.bind_some,
        hg p a post h', List.foldl_append]
      rfl
  rw [evF_foldF_eq]
  exact run _ xs [] rfl (List.append_nil _).symm

/-- Each of a sequence with its place, counted from 1. -/
def numberedF : Form :=
  .comp (foldF (.comp (.prim "concat") (.pair (.sel 2) (listF [.pair (.sel 1)
    (.comp (.prim "+") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 1))))])))) (.pair (.prim "id") (.const (.q [])))

def numbered (xs : List Obj) : List Obj := xs.zipIdx.map fun (x, i) => .q [x, .n (i + 1)]

/-- A fold that puts each with its place is the sequence numbered. -/
theorem foldl_number : ∀ (xs ys : List Obj),
    xs.foldl (fun s a => s ++ [Obj.q [a, .n (s.length + 1)]]) ys = ys ++ (xs.zipIdx ys.length).map fun (x, i) => .q [x, .n (i + 1)]
  | [], _ => by simp
  | x :: xs, ys => by simp [foldl_number xs, List.zipIdx_cons]

theorem evF_numberedF (xs : List Obj) (hl : xs.length < 2 ^ 62) : evF numberedF (.q xs) = some (.q (numbered xs)) := by
  rw [numberedF, evF_comp, evF_pair, evF_prim, prim_id, evF_const]
  have h := evF_foldF (step := .comp (.prim "concat") (.pair (.sel 2) (listF [.pair (.sel 1)
      (.comp (.prim "+") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 1))))])))
    (ea := id) (es := Obj.q) (st := fun s a => s ++ [Obj.q [a, .n (s.length + 1)]]) xs [] (fun pre a post e => ?_)
  · simpa [foldl_number, numbered] using h
  · have len : (pre.foldl (fun s a => s ++ [Obj.q [a, .n (s.length + 1)]]) []).length = pre.length := by simp [foldl_number]
    have small : pre.length < 2 ^ 62 := by rw [e] at hl; simp at hl; omega
    generalize pre.foldl _ _ = s at len ⊢
    have plus : prim "+" (.q [.n s.length, .n 1]) = some (.n (s.length + 1)) := prim_plus _ _ (by omega)
    simp [evF_comp, evF_pair, evF_sel, evF_prim, evF_listF, evF_const, prim_concat2, plus,
      show prim "length" (.q s) = some (.n s.length) from rfl]

end Made
end Core

/-! ## What a form's object means

The object of a form (Form.lam), as a function of a program, answers what the form's lambda answers (Form.toV). So a form
that is made from an object by lambda does what the theorems say of the form. -/
namespace Core.Made
open Mu Algebra

theorem primO_toV (p : String) : (primO p).toV = primV p := by
  by_cases h1 : p = "concat"; · subst h1; rfl
  by_cases h2 : p = "member"; · subst h2; rfl
  by_cases h3 : p = "dedup"; · subst h3; rfl
  by_cases h4 : p = "value:text_add"; · subst h4; rfl
  rw [primV_of h4]
  simp [primO, primName]

theorem lst_toV : ∀ fs : List Obj, fs ≠ [] → (lst fs).toV = .q (.s "CONS" :: fs.map Obj.toV).toArray
  | [], h => absurd rfl h
  | f :: fs, _ => by simp [lst]

section
variable {defs : Defs} {reg : Reg} (hb : BaseDefs defs)
include hb

/-- Functions that mean the same, put together in one way, mean the same. -/
theorem put {h : String} {as bs : List V} (hq : (overForm id (.s h :: as)).isSome = true) (hm : as.map (Den defs reg) = bs.map (Den defs reg)) :
    Den defs reg (.q (.s h :: as).toArray) = Den defs reg (.q (.s h :: bs).toArray) :=
  Den_args defs reg hb.base hb.insert hb.while_ hq hm

theorem put_comp {a b c d : V} (h : Den defs reg a = Den defs reg b) (k : Den defs reg c = Den defs reg d) :
    Den defs reg (.q #[.s "COMP", a, c]) = Den defs reg (.q #[.s "COMP", b, d]) := put hb (h := "COMP") (as := [a, c]) (bs := [b, d]) rfl (by simp [h, k])
theorem put_cons {a b c d : V} (h : Den defs reg a = Den defs reg b) (k : Den defs reg c = Den defs reg d) :
    Den defs reg (.q #[.s "CONS", a, c]) = Den defs reg (.q #[.s "CONS", b, d]) := put hb (h := "CONS") (as := [a, c]) (bs := [b, d]) rfl (by simp [h, k])

omit hb in
theorem fns_listOf {g : Obj} {fs : List Obj} (h : fnsOf g = some fs) : listOf? g.toV = some (fs.map Obj.toV) := by
  unfold fnsOf at h
  split at h
  · injection h with h; subst h; simp [listOf?]
  · injection h with h; subst h; simp [listOf?]
  · cases h

/-- **The object of a form means what its lambda means.** -/
theorem Den_lam : ∀ f : Form, Den defs reg f.lam.toV = Den defs reg f.toV := by
  intro f
  induction f with
  | prim p => rw [Form.lam, primO_toV]; rfl
  | sel k => rfl
  | const c => simp [Form.lam, con, Form.toV]
  | pair f g ihf ihg => simpa [Form.lam, lst, Form.toV] using put_cons hb ihf ihg
  | alpha f ih =>
    simpa [Form.lam, alp, Form.toV] using put hb (h := "ALPHA") (as := [f.lam.toV]) (bs := [f.toV]) rfl (by simp [ih])
  | insert f ih =>
    simpa [Form.lam, Form.toV] using put hb (h := "INSERT") (as := [f.lam.toV]) (bs := [f.toV]) rfl (by simp [ih])
  | cond p f g ihp ihf ihg =>
    simpa [Form.lam, ite', Form.toV] using
      put hb (h := "COND") (as := [p.lam.toV, f.lam.toV, g.lam.toV]) (bs := [p.toV, f.toV, g.toV]) rfl (by simp [ihp, ihf, ihg])
  | filter p ih =>
    have one := put hb (reg := reg) (h := "COND") (as := [p.lam.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]])
      (bs := [p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]) rfl (by simp [ih])
    have two := put hb (reg := reg) (h := "ALPHA") (as := [.q #[.s "COND", p.lam.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]])
      (bs := [.q #[.s "COND", p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]]) rfl (by simpa using one)
    simpa [Form.lam, fil, cmp, alp, ite', lst, con, Form.toV] using put_comp hb (a := .s "theta:flatten") (b := .s "theta:flatten") rfl two
  | iter n f ih =>
    rw [Form.lam, Form.toV]
    split
    · have step : Den defs reg (.q #[.s "COMP", f.lam.toV, .n 2]) = Den defs reg (.q #[.s "COMP", f.toV, .n 2]) := put_comp hb ih rfl
      have body := put_cons hb (a := .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]]) rfl step
      have loop := put hb (reg := reg) (h := "WHILE") (as := [Form.toV.iterTest n, Form.toV.iterStep f.lam.toV]) (bs := [Form.toV.iterTest n, Form.toV.iterStep f.toV]) rfl
        (by simp [Form.toV.iterStep, body])
      have : (iterO n f.lam).toV = Form.toV.iterLoop n f.lam.toV := by
        simp [iterO, cmp, lst, con, Form.toV.iterLoop, Form.toV.iterTest, Form.toV.iterStep]
      rw [this]
      exact put_comp hb rfl (put_comp hb (by simpa using loop) rfl)
    · rename_i h
      clear h
      induction n with
      | zero => rfl
      | succ n ihn => simpa [iterAllO, cmp, Form.toV.iterV] using put_comp hb ihn ih
  | comp f g ihf ihg =>
    have plain := put_comp hb ihf ihg
    by_cases h : (∀ a b, g ≠ .pair a b) ∨ f ≠ .prim "apndl"
    · rw [lam_comp f g h]; simpa [cmp, Form.toV] using plain
    · have hf : f = .prim "apndl" := by
        cases Classical.em (f = .prim "apndl") with
        | inl h => exact h
        | inr n => exact absurd (.inr n) h
      obtain ⟨a, b, hg⟩ : ∃ a b, g = .pair a b := by
        refine Classical.byContradiction fun n => h (.inl fun a b e => n ⟨a, b, e⟩)
      subst hf hg
      rw [Form.lam]
      split
      · rename_i fs e
        refine Eq.trans ?_ plain
        have := Den_consOf defs reg hb.base hb.apndl (cmp (.a "apndl") (lst [a.lam, b.lam])).toV
        rw [show consOf (cmp (.a "apndl") (lst [a.lam, b.lam])).toV = (lst (a.lam :: fs)).toV by
          simp [consOf, cmp, lst, fns_listOf e, form]] at this
        rw [this]
        simp [cmp, Form.lam, primO, lst]
      · have e : (cmp (.a "apndl") (lst [a.lam, b.lam])).toV = .q #[.s "COMP", (Form.prim "apndl").lam.toV, (Form.pair a b).lam.toV] := by
          simp [cmp, Form.lam, primO, lst]
        rw [e]; exact plain
end

/-! ## Equation K -/

DEFS_OF("../../../../lambda/base", "MADE");

/-- What lambda/base says of MADE: over ⟨⟨MADE, m, o⟩, x⟩, what m makes of o is applied to x. -/
theorem made_is_lambdas : L.MADE = form "COMP" [.s "apply", form "CONS" [form "COMP" [.s "apply", .s "tl", .n 1], .n 2]] := rfl

/-- An object of a kind: applied to anything, the function that the kind's maker makes of it is. -/
def madeV (maker : String) (o : Obj) : V := form "MADE" [.s maker, o.toV]

/-- **(ρ⟨MADE, m, o⟩):x = (m:o):x.** -/
theorem Den_made {defs : Defs} {reg : Reg} (hb : BaseDefs defs) (hm : defs["MADE"]? = some L.MADE) (m o x : V) :
    Den defs reg (form "MADE" [m, o]) x = (Den defs reg m o).bind fun f => Den defs reg f x := by
  have hc : defs.contains "MADE" = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hm]; rfl
  rw [Den_meta defs reg hc, Den_def defs reg hm, made_is_lambdas, Den_comp defs reg hb.base.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb.base]
  simp only [List.mapM_cons, List.mapM_nil, Den_comp defs reg hb.base.comp, compL, Option.bind_eq_bind, Option.bind_some, Den_sel, select]
  have one : Den defs reg (.s "tl") (form "MADE" [m, o]) = some (.q #[m, o]) := by
    rw [Den_prim defs reg hb.base.tl (by decide)]; rfl
  simp [one, Den_apply defs reg hb.base.apply]
  cases Den defs reg m o with
  | none => rfl
  | some f => simp [Den_apply defs reg hb.base.apply]

/-- **What a kind's maker makes of an object is what the object does.** Where a maker makes a form of an object, the
object, applied as a function of the program, answers what the form does, of whatever it is applied to. -/
theorem made_means {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hm : defs["MADE"]? = some L.MADE) {maker : String} {m f : Form} {o : Obj}
    (hk : Den defs reg (.s maker) = Den defs reg m.toV) (pure : m.usesDedup = false) (h : Makes o m f) :
    Den defs reg (madeV maker o) = Den defs reg f.toV := by
  funext x
  rw [madeV, Den_made hd.toBaseDefs hm, hk, bridge_pure hd m pure o _ h, Option.bind_some, Den_lam hd.toBaseDefs]

end Core.Made
