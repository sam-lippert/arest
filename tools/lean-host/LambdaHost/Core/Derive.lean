import LambdaHost.Core.FP
/-
EVERY PAIR OF TWO LISTS, AS A FORM. A join pairs each row it has with each fact of a leg's type (Core.JoinForm); the
pairing is Backus's distribute twice and a concatenation (pairs2F), and it answers every pair in order
(pairs2_correct). Binary and joinSpec say the two-leg chain "A r C if A p B and B q C" over binary facts, the rule
Core.Join.chain_derive holds a join to.
-/
namespace Core

/-- Every pair of a fact of one list and a fact of another. -/
def pairs2F (xs ys : Form) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.comp (.prim "distr") (.pair xs ys)))

theorem pairs2_correct (xs ys : Form) (x : Obj) (as bs : List Obj) (hx : evF xs x = some (.q as))
    (hy : evF ys x = some (.q bs)) :
    evF (pairs2F xs ys) x = some (.q (as.flatMap fun a => bs.map fun b => .q [a, b])) := by
  rw [pairs2F, evF_comp, evF_comp, evF_comp, evF_pair, hx, hy]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, evF_alpha,
    mapM_some (evF (.prim "distl")) (fun o => match o with | .q [a, _] => .q (bs.map fun b => .q [a, b]) | o => o)]
  · rw [Option.map_some, Option.bind_some, List.map_map]
    have : ((fun o => match o with | .q [a, _] => Obj.q (bs.map fun b => .q [a, b]) | o => o) ∘
        fun y => Obj.q [y, .q bs]) = Obj.q ∘ fun a => bs.map fun b => .q [a, b] := by
      funext a; rfl
    rw [this, ← List.map_map, evF_prim, prim_concat, List.flatMap]
  · intro o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    exact (evF_prim _ _).trans (prim_distl a bs)

/-- A binary fact as two values. -/
def Binary (P : List Fact) (ft : String) : Prop := ∀ v ∈ ofType P ft, v.length = 2

/-- What it should derive: for each fact ⟨a, b⟩ of p and ⟨b', c⟩ of q with b = b', the pair ⟨a, c⟩. -/
def joinSpec (P : List Fact) (p q : String) : List (String × String) :=
  (ofType P p).flatMap fun x => (ofType P q).filterMap fun y =>
    match x, y with
    | [a, b], [b', c] => if b == b' then some (a, c) else none
    | _, _ => none

end Core
