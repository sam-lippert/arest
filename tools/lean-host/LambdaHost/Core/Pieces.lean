import LambdaHost.Core.FP
/-
A LONG LIST OF FACTS SAID IN PIECES. A constant is written as one text, so one fact more in a list of many would write
them all again. Here the list is cut after each fact whose hash says so, about one in 256, and is the pieces put
together (pieces_run). Where it is cut depends on the fact there alone, so a fact that comes or goes changes its own
piece, and every other is the one that the compile before wrote.
-/
namespace Core

/-- A list cut after each member whose hash is a multiple of n. -/
def cutAfter {α : Type} [Hashable α] (n : UInt64) (xs : List α) : List (List α) :=
  xs.foldr (init := []) fun x ps => match ps with
    | [] => [[x]]
    | p :: ps => if hash x % n == 0 then [x] :: p :: ps else (x :: p) :: ps

theorem cutAfter_flatten {α : Type} [Hashable α] (n : UInt64) (xs : List α) : (cutAfter n xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold cutAfter at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i h
      rw [h] at ih
      simp at ih
      simp [← ih]
    · rename_i p ps h
      rw [h] at ih
      split <;> simp [← ih]

/-- Facts as a population, whatever is asked of it, its pieces constants of their own. -/
def pieces (fs : List Fact) : Form :=
  .comp (.prim "concat") (listF ((cutAfter 256 fs).map fun p => .const (popObj p)))

theorem pieces_run (fs : List Fact) (x : Obj) : evF (pieces fs) x = some (popObj fs) := by
  have h : ∀ ps : List (List Fact), (ps.map fun p => Form.const (popObj p)).mapM (fun f => evF f x) =
      some (ps.map popObj) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [List.mapM_cons, ih, evF]
  have g : ∀ ps : List (List Fact), (ps.map popObj).mapM Obj.seq? = some (ps.map fun p => p.map Fact.obj) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [List.mapM_cons, ih, popObj, Obj.seq?]
  rw [pieces, evF, evF_listF, h]
  simp only [Option.map_some, Option.bind_some, evF, prim, g]
  show some (Obj.q ((cutAfter 256 fs).map (List.map Fact.obj)).flatten) = _
  rw [popObj, ← List.map_flatten, cutAfter_flatten]

end Core
