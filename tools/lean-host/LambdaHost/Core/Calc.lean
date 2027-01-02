import LambdaHost.Core.Way
import LambdaHost.Core.RunCost

/-! # A way of answering that holds a whole write

What a write's program asks of the mu beside the core's forms: the neighbours of one name together, texts joined, a
definition applied by its name, a name that stands for a form, and a loop. A Calc is a way of answering them with two
limits, on a loop's rounds and on what a state holds. Of a Steady one it is proved what a write finds, so of the two that
there are: that the mu answers so, which needs no limit, and that it does in so many steps, which they bound. -/
namespace Core.Reach
open Mu Algebra

structure Calc where
  /-- a form answers so -/
  R : Form → Obj → Obj → Prop
  /-- a definition of the app answers so, asked by its name -/
  C : String → Obj → Obj → Prop
  /-- a name stands for a form -/
  Std : String → Form → Prop
  /-- a name stands for the loop of a body, while the second of its state is not empty -/
  Loop : String → Form → Prop
  rounds : Nat
  /-- what a loop may hold in a round -/
  small : Obj → Prop

/-- The rounds of a loop, each state one that it may hold, until its test fails. -/
inductive Rounds (c : Calc) (test f : Form) : Nat → Obj → Obj → Prop
  | stop {x : Obj} : evF test x = some (tv false) → c.small x → Rounds c test f 0 x x
  | step {n : Nat} {x y z : Obj} : evF test x = some (tv true) → c.small x → c.R f x y → Rounds c test f n y z →
      Rounds c test f (n + 1) x z

/-- A loop's test: that a part of its state is not empty. -/
def someAt (k : Nat) : Form := op "not" (op "null" (.sel k))

structure Steady (c : Calc) : Prop extends Way c.R where
  /-- a form gives one answer -/
  same : ∀ {f : Form} {x v u : Obj}, c.R f x v → c.R f x u → v.toV = u.toV
  runs : ∀ {α : Type} (name : α → String) (enc : α → Obj) (xs : List α), xs.length < 2 ^ 61 →
    c.R (.prim "rmap:runs") (.q (xs.map fun x => .q [.a (name x), enc x]))
      (.q ((DS.runsL (fun a b => name a == name b) xs).map fun r => .q (r.map fun x => .q [.a (name x), enc x])))
  implode : ∀ (sep : String) (ys : List String), c.R (.prim "implode") (.q [.a sep, .q (ys.map .a)]) (.a (sep.intercalate ys))
  apply : ∀ {k : String} {x v : Obj}, c.C k x v → c.R (.prim "apply") (.q [.a k, x]) v
  said : ∀ {k : String} {f : Form} {x v : Obj}, c.Std k f → c.R f x v → c.C k x v
  named : ∀ {k : String} {f : Form} {x v : Obj}, primV k = .s k → c.Std k f → c.R f x v → c.R (.prim k) x v
  loop : ∀ {k : String} {f : Form} {n : Nat} {x v : Obj}, primV k = .s k → c.Loop k f → n ≤ c.rounds → Rounds c (someAt 2) f n x v → c.R (.prim k) x v

/-! The rules by the names that they have of the mu's answers, so that a proof reads the same of any way. -/
namespace Calc.R
variable {c : Calc} (w : Steady c)
include w

theorem pure {f : Form} (hu : f.usesDedup = false) {x v : Obj} (h : evF f x = some v) : c.R f x v := w.toWay.pure hu h
theorem comp {f g : Form} {x u v : Obj} (hg : c.R g x u) (hf : c.R f u v) : c.R (.comp f g) x v := w.toWay.comp hg hf
theorem pair {f g : Form} {x u v : Obj} (hf : c.R f x u) (hg : c.R g x v) : c.R (.pair f g) x (.q [u, v]) := w.toWay.pair hf hg
theorem each {α : Type} {f : Form} {enc out : α → Obj} {xs : List α} (h : ∀ a ∈ xs, c.R f (enc a) (out a)) :
    c.R (.alpha f) (.q (xs.map enc)) (.q (xs.map out)) := w.toWay.each h
theorem nil {x : Obj} : c.R (listF []) x (.q []) := w.toWay.nil
theorem cons {f : Form} {fs : List Form} {x v : Obj} {vs : List Obj} (hf : c.R f x v) (hs : c.R (listF fs) x (.q vs)) :
    c.R (listF (f :: fs)) x (.q (v :: vs)) := w.toWay.cons hf hs
theorem op {k : String} {f : Form} {x u v : Obj} (hk : (k == "dedup") = false) (hf : c.R f x u) (h : prim k u = some v) :
    c.R (Reach.op k f) x v := w.toWay.op hk hf h
theorem bin {k : String} {f g : Form} {x a b v : Obj} (hk : (k == "dedup") = false) (hf : c.R f x a) (hg : c.R g x b)
    (h : prim k (.q [a, b]) = some v) : c.R (Reach.bin k f g) x v := w.toWay.bin hk hf hg h
theorem const {o x : Obj} : c.R (.const o) x o := w.toWay.const
theorem one {f : Form} {x v : Obj} (h : c.R f x v) : c.R (.alpha f) (.q [x]) (.q [v]) := w.toWay.one h
theorem cond {p f g : Form} {x v : Obj} {b : Bool} (hp : c.R p x (tv b)) (hf : b = true → c.R f x v) (hg : b = false → c.R g x v) :
    c.R (.cond p f g) x v := w.toWay.cond hp hf hg
theorem when {p f g : Form} {x v : Obj} {b : Bool} (hu : p.usesDedup = false) (hp : evF p x = some (tv b))
    (hf : b = true → c.R f x v) (hg : b = false → c.R g x v) : c.R (.cond p f g) x v := w.toWay.when hu hp hf hg
theorem dedup {f : Form} {x : Obj} {xs : List Obj} (hf : c.R f x (.q xs)) (small : xs.length < 2 ^ 62) :
    c.R (Reach.op "dedup" f) x (.q (dedupL xs)) := w.toWay.dedup hf small
theorem named {k : String} {f : Form} {x v : Obj} (hk : primV k = .s k) (h : c.Std k f) (hf : c.R f x v) : c.R (.prim k) x v := Steady.named w hk h hf
end Calc.R
end Core.Reach
